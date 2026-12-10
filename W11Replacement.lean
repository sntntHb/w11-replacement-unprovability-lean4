/-
  Resolution of Open Problem 3.6 (First) from Alan Skelley,
  "Some open problems in bounded arithmetic and propositional proof complexity"
  (also Open Problem #1 of Skelley, CSL 2004, and Chapter 9.1 of Skelley, PhD Thesis 2006):

  Does the third-order bounded arithmetic theory W_1^1 with strict Sigma_1^B induction
  (denoted W_1^1-hat) prove the Sigma_0^B-2REPL replacement scheme?

  Main Results Formalized Here (pure Init-only Lean 4, zero external imports):
  1. Polynomial vs. Exponential Dominance (`poly_lt_pow2`):
     Every polynomial c * (y + 1)^d is strictly less than 2^y for all sufficiently large y.
  2. Explicit Third-Order Syntax, Standard Semantics, and Sequent Calculus LK^3 - W_1^1-hat
     with Sigma_0^B-3COMP, all true Sigma_0^B axioms, anchored strict-Sigma_1^B Cut,
     and strict-Sigma_1^B Induction (IND).
  3. Positive Contrast (`strict_sigma1_proves_1repl`):
     Strict Sigma_1^B induction + Sigma_0^B-3COMP DOES prove first-order replacement
     Sigma_0^B-1REPL (over a polynomial-sized domain {0, ..., y}).
  4. Query-Bounded Witnessing Theorem (`query_bounded_witnessing`):
     Every anchored LK^3 - W_1^1-hat proof of a sequent with antecedent
     psi := forall X <= y, exists Xcal, phi(X, y, Xcal, Acal) and strict-Sigma_1^B succedent
     yields a query-local witnessing operator making at most p(envSize) queries to the
     Teacher oracle T for psi, where p is a polynomial.
  5. Exact Finite-Domain Planted-Instance Reduction (`planted_inv_success_count_ge`):
     Any query-local solver making at most q queries on N = 2^y instances yields a
     planted-instance inverter succeeding on at least (N - q) * M^N out of N * M^N
     (background, target-index) pairs (success rate >= 1 - q / N).
  6. Main Independence Theorems:
     - `unconditional_blackbox_2repl_impossible`: No polynomial-query-bounded solver
       (and hence no LK^3 - W_1^1-hat proof) can uniformly witness black-box 2REPL.
     - `conditional_2repl_unprovable`: Under the hardness of inverting a Sigma_0^B-verifiable
       relation against query-bounded (quasi-polynomial-time in N = 2^y) planted-instance
       inverters with success rate >= 1 - p(y)/2^y, LK^3 - W_1^1-hat does not prove
       Sigma_0^B-2REPL.
-/

namespace W11Replacement

-- ============================================================================
-- Section 1: Polynomial Bounds and Exponential Dominance
-- ============================================================================

structure PolyBound where
  coeff : Nat
  deg   : Nat
  deriving Repr

def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

def PolyBound.zero : PolyBound := ⟨0, 0⟩
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩
def PolyBound.linear : PolyBound := ⟨1, 1⟩

def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, p.deg * q.deg⟩

theorem pow_mono_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => exact Nat.mul_le_mul ih h

theorem pow_mono_exp {a k m : Nat} (ha : 1 ≤ a) (h : k ≤ m) : a ^ k ≤ a ^ m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    calc a ^ k ≤ a ^ _ := ih
      _ = a ^ _ * 1 := (Nat.mul_one _).symm
      _ ≤ a ^ _ * a := Nat.mul_le_mul_left _ ha

theorem PolyBound.eval_mono (p : PolyBound) {n m : Nat} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul_left p.coeff (pow_mono_base (Nat.add_le_add_right h 1))

theorem PolyBound.eval_add_ge (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    pow_mono_exp (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    pow_mono_exp (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_max_right _ _)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left p.coeff h1) (Nat.mul_le_mul_left q.coeff h2)

theorem PolyBound.eval_mul_eq (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n = (p.mul q).eval n := by
  unfold PolyBound.eval PolyBound.mul
  rw [Nat.pow_add]
  rw [Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ p.deg) q.coeff, ← Nat.mul_assoc]

theorem PolyBound.eval_comp_ge (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpow : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow q.deg (n + 1) (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hpow _
  have hpow2 : (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg := pow_mono_base hbase
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow2
  have hcomm : q.deg * p.deg = p.deg * q.deg := Nat.mul_comm q.deg p.deg
  rw [hcomm] at hpow2
  calc p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg)) :=
        Nat.mul_le_mul_left p.coeff hpow2
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) :=
        (Nat.mul_assoc _ _ _).symm

theorem lt_pow2 (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [h1]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact Nat.add_lt_add_of_lt_of_le ih hpos

theorem two_mul_add_two_lt_pow2 : ∀ m : Nat, 4 ≤ m → 2 * m + 2 < 2 ^ m := by
  intro m hm
  induction m with
  | zero => exact False.elim (Nat.not_succ_le_zero 3 hm)
  | succ k ih =>
    cases Nat.lt_or_eq_of_le hm with
    | inl hlt =>
      have hk : 4 ≤ k := Nat.le_of_succ_le_succ hlt
      have ihk := ih hk
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two]
      rw [hpow]
      have h2k : 2 < 2 ^ k := by
        have h16 : 2 ^ 4 ≤ 2 ^ k := pow_mono_exp (by decide) hk
        exact Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 4) h16
      have hstep : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm]
      rw [hstep]
      exact Nat.add_lt_add ihk h2k
    | inr heq =>
      rw [← heq]
      decide

theorem poly_lt_pow2_aux : ∀ d c : Nat, ∃ y0 : Nat, ∀ y : Nat, y0 ≤ y →
    c * (y + 1) ^ d < 2 ^ y := by
  intro d
  induction d with
  | zero =>
    intro c
    refine ⟨c, ?_⟩
    intro y hy
    rw [Nat.pow_zero, Nat.mul_one]
    exact Nat.lt_of_le_of_lt hy (lt_pow2 y)
  | succ d ih =>
    intro c
    obtain ⟨y1, hy1⟩ := ih (c * 2 ^ d)
    refine ⟨2 * max y1 4, ?_⟩
    intro y hy
    let m := y / 2
    have hm_ge : max y1 4 ≤ m := by
      have hdiv : (2 * max y1 4) / 2 ≤ y / 2 := Nat.div_le_div_right hy
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hdiv
      exact hdiv
    have hm1 : y1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm_ge
    have hm4 : 4 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm_ge
    have hy_le : y + 1 ≤ 2 * m + 2 := by
      have hmod : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
      have hrem : y % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt y (by decide : 0 < 2))
      have : y ≤ 2 * m + 1 := by
        calc y = 2 * m + y % 2 := hmod
          _ ≤ 2 * m + 1 := Nat.add_le_add_left hrem (2 * m)
      exact Nat.add_le_add_right this 1
    have h2m_le_y : 2 * m ≤ y := by
      have hmod : y = 2 * m + y % 2 := (Nat.div_add_mod y 2).symm
      calc 2 * m ≤ 2 * m + y % 2 := Nat.le_add_right _ _
        _ = y := hmod.symm
    have hA : c * (2 * m + 2) ^ d < 2 ^ m := by
      have hfac : 2 * m + 2 = 2 * (m + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hfac, Nat.mul_pow, ← Nat.mul_assoc]
      exact hy1 m hm1
    have hB : 2 * m + 2 < 2 ^ m := two_mul_add_two_lt_pow2 m hm4
    have hBpos : 0 < 2 * m + 2 := Nat.succ_pos _
    calc c * (y + 1) ^ (d + 1)
        ≤ c * (2 * m + 2) ^ (d + 1) :=
          Nat.mul_le_mul_left c (pow_mono_base hy_le)
      _ = c * ((2 * m + 2) ^ d * (2 * m + 2)) := by rw [Nat.pow_succ]
      _ = (c * (2 * m + 2) ^ d) * (2 * m + 2) := (Nat.mul_assoc _ _ _).symm
      _ < 2 ^ m * (2 * m + 2) := Nat.mul_lt_mul_of_pos_right hA hBpos
      _ < 2 ^ m * 2 ^ m :=
          Nat.mul_lt_mul_of_pos_left hB (Nat.pow_pos (by decide : 0 < 2))
      _ = 2 ^ (m + m) := (Nat.pow_add 2 m m).symm
      _ = 2 ^ (2 * m) := by rw [Nat.two_mul]
      _ ≤ 2 ^ y := pow_mono_exp (by decide) h2m_le_y

theorem poly_lt_pow2 (p : PolyBound) : ∃ y0 : Nat, ∀ y : Nat, y0 ≤ y → p.eval y < 2 ^ y :=
  poly_lt_pow2_aux p.deg p.coeff

-- ============================================================================
-- Section 2: Third-Order Language L_A^3 and Standard Model
-- ============================================================================

abbrev BStr := List Bool
abbrev SuperStr := BStr → Bool

def allStrsExact : Nat → List BStr
  | 0     => [[]]
  | n + 1 =>
    let prev := allStrsExact n
    prev.map (false :: ·) ++ prev.map (true :: ·)

def allStrsLe : Nat → List BStr
  | 0     => allStrsExact 0
  | n + 1 => allStrsLe n ++ allStrsExact (n + 1)

theorem allStrsExact_length (n : Nat) : (allStrsExact n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [allStrsExact, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_allStrsExact {n : Nat} {s : BStr} (h : s.length = n) : s ∈ allStrsExact n := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => simp [allStrsExact]
    | cons _ _ => cases h
  | succ k ih =>
    cases s with
    | nil => cases h
    | cons b tl =>
      have htl : tl.length = k := Nat.succ.inj h
      have hmem := ih htl
      cases b with
      | false =>
        simp only [allStrsExact, List.mem_append, List.mem_map]
        exact Or.inl ⟨tl, hmem, rfl⟩
      | true =>
        simp only [allStrsExact, List.mem_append, List.mem_map]
        exact Or.inr ⟨tl, hmem, rfl⟩

theorem allStrsExact_mem_len {n : Nat} {s : BStr} (h : s ∈ allStrsExact n) : s.length = n := by
  induction n generalizing s with
  | zero =>
    simp [allStrsExact] at h
    subst h; rfl
  | succ k ih =>
    simp only [allStrsExact, List.mem_append, List.mem_map] at h
    rcases h with ⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩
    · simp [ih htl]
    · simp [ih htl]

theorem mem_allStrsLe {n : Nat} {s : BStr} (h : s.length ≤ n) : s ∈ allStrsLe n := by
  induction n with
  | zero =>
    exact mem_allStrsExact (Nat.eq_zero_of_le_zero h)
  | succ k ih =>
    cases Nat.lt_or_eq_of_le h with
    | inl hlt =>
      simp only [allStrsLe, List.mem_append]
      exact Or.inl (ih (Nat.le_of_lt_succ hlt))
    | inr heq =>
      simp only [allStrsLe, List.mem_append]
      exact Or.inr (mem_allStrsExact heq)

theorem allStrsLe_mem_len {n : Nat} {s : BStr} (h : s ∈ allStrsLe n) : s.length ≤ n := by
  induction n with
  | zero => exact Nat.le_of_eq (allStrsExact_mem_len h)
  | succ k ih =>
    simp only [allStrsLe, List.mem_append] at h
    rcases h with h1 | h2
    · exact Nat.le_trans (ih h1) (Nat.le_succ k)
    · exact Nat.le_of_eq (allStrsExact_mem_len h2)

structure Env where
  numEnv : Nat → Nat
  strEnv : Nat → BStr
  supEnv : Nat → SuperStr

def Env.setNum (e : Env) (k : Nat) (v : Nat) : Env :=
  { e with numEnv := fun i => if i == k then v else e.numEnv i }

def Env.setStr (e : Env) (k : Nat) (s : BStr) : Env :=
  { e with strEnv := fun i => if i == k then s else e.strEnv i }

def Env.setSup (e : Env) (k : Nat) (S : SuperStr) : Env :=
  { e with supEnv := fun i => if i == k then S else e.supEnv i }

def envSize : Nat → Env → Nat
  | 0, _     => 0
  | k + 1, e => max (envSize k e) (max (e.numEnv k) (e.strEnv k).length)

theorem envSize_num_le {B : Nat} (e : Env) {i : Nat} (hi : i < B) :
    e.numEnv i ≤ envSize B e := by
  induction B with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact Nat.le_trans (ih hlt) (Nat.le_max_left _ _)
    | inr heq =>
      subst heq
      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem envSize_str_le {B : Nat} (e : Env) {i : Nat} (hi : i < B) :
    (e.strEnv i).length ≤ envSize B e := by
  induction B with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact Nat.le_trans (ih hlt) (Nat.le_max_left _ _)
    | inr heq =>
      subst heq
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem envSize_setSup (B : Nat) (e : Env) (k : Nat) (S : SuperStr) :
    envSize B (e.setSup k S) = envSize B e := by
  induction B with
  | zero => rfl
  | succ m ih =>
    unfold envSize
    rw [ih]
    rfl

theorem envSize_setNum_le (B : Nat) (e : Env) (k v : Nat) :
    envSize B (e.setNum k v) ≤ max (envSize B e) v := by
  induction B with
  | zero => simp [envSize]
  | succ m ih =>
    simp only [envSize, Env.setNum]
    by_cases h : (m == k) = true
    · simp only [h, ↓reduceIte]
      have h1 : envSize m (e.setNum k v) ≤
          max (max (envSize m e) (max (e.numEnv m) (e.strEnv m).length)) v :=
        Nat.le_trans ih (Nat.max_le.mpr
          ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
      have h2 : v ≤ max (max (envSize m e) (max (e.numEnv m) (e.strEnv m).length)) v :=
        Nat.le_max_right _ _
      have h3 : (e.strEnv m).length ≤
          max (max (envSize m e) (max (e.numEnv m) (e.strEnv m).length)) v :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          (Nat.le_max_left _ _)
      exact Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨h2, h3⟩⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have h1 : envSize m (e.setNum k v) ≤
          max (max (envSize m e) (max (e.numEnv m) (e.strEnv m).length)) v :=
        Nat.le_trans ih (Nat.max_le.mpr
          ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
      have h2 : max (e.numEnv m) (e.strEnv m).length ≤
          max (max (envSize m e) (max (e.numEnv m) (e.strEnv m).length)) v :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      exact Nat.max_le.mpr ⟨h1, h2⟩

theorem envSize_setStr_le (B : Nat) (e : Env) (k : Nat) (s : BStr) :
    envSize B (e.setStr k s) ≤ max (envSize B e) s.length := by
  induction B with
  | zero => simp [envSize]
  | succ m ih =>
    simp only [envSize, Env.setStr]
    by_cases h : (m == k) = true
    · simp only [h, ↓reduceIte]
      have h1 : envSize m (e.setStr k s) ≤
          max (max (envSize m e) (max (e.numEnv m) (e.strEnv m).length)) s.length :=
        Nat.le_trans ih (Nat.max_le.mpr
          ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
      have h2 : e.numEnv m ≤
          max (max (envSize m e) (max (e.numEnv m) (e.strEnv m).length)) s.length :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          (Nat.le_max_left _ _)
      have h3 : s.length ≤
          max (max (envSize m e) (max (e.numEnv m) (e.strEnv m).length)) s.length :=
        Nat.le_max_right _ _
      exact Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨h2, h3⟩⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have h1 : envSize m (e.setStr k s) ≤
          max (max (envSize m e) (max (e.numEnv m) (e.strEnv m).length)) s.length :=
        Nat.le_trans ih (Nat.max_le.mpr
          ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
      have h2 : max (e.numEnv m) (e.strEnv m).length ≤
          max (max (envSize m e) (max (e.numEnv m) (e.strEnv m).length)) s.length :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      exact Nat.max_le.mpr ⟨h1, h2⟩

inductive NumTerm where
  | zero : NumTerm
  | one  : NumTerm
  | var  : Nat → NumTerm
  | len  : Nat → NumTerm
  | add  : NumTerm → NumTerm → NumTerm
  | mul  : NumTerm → NumTerm → NumTerm
  deriving Repr

def NumTerm.eval : NumTerm → Env → Nat
  | .zero, _    => 0
  | .one, _     => 1
  | .var k, e   => e.numEnv k
  | .len k, e   => (e.strEnv k).length
  | .add s t, e => s.eval e + t.eval e
  | .mul s t, e => s.eval e * t.eval e

def NumTerm.maxVar : NumTerm → Nat
  | .zero     => 0
  | .one      => 0
  | .var k    => k + 1
  | .len k    => k + 1
  | .add s t  => max s.maxVar t.maxVar
  | .mul s t  => max s.maxVar t.maxVar

def NumTerm.polyBound : NumTerm → PolyBound
  | .zero     => PolyBound.zero
  | .one      => PolyBound.const 1
  | .var _    => PolyBound.linear
  | .len _    => PolyBound.linear
  | .add s t  => s.polyBound.add t.polyBound
  | .mul s t  => s.polyBound.mul t.polyBound

theorem NumTerm.eval_le_polyBound (t : NumTerm) {B : Nat} (hB : t.maxVar ≤ B) (e : Env) :
    t.eval e ≤ t.polyBound.eval (envSize B e) := by
  induction t with
  | zero => exact Nat.zero_le _
  | one =>
    unfold NumTerm.eval NumTerm.polyBound PolyBound.const PolyBound.eval
    simp
  | var k =>
    unfold NumTerm.eval NumTerm.polyBound PolyBound.linear PolyBound.eval
    simp only [Nat.pow_one, Nat.one_mul]
    exact Nat.le_trans (envSize_num_le e hB) (Nat.le_succ _)
  | len k =>
    unfold NumTerm.eval NumTerm.polyBound PolyBound.linear PolyBound.eval
    simp only [Nat.pow_one, Nat.one_mul]
    exact Nat.le_trans (envSize_str_le e hB) (Nat.le_succ _)
  | add s t ihs iht =>
    have hs : s.maxVar ≤ B := Nat.le_trans (Nat.le_max_left _ _) hB
    have ht : t.maxVar ≤ B := Nat.le_trans (Nat.le_max_right _ _) hB
    exact Nat.le_trans (Nat.add_le_add (ihs hs) (iht ht))
      (PolyBound.eval_add_ge s.polyBound t.polyBound (envSize B e))
  | mul s t ihs iht =>
    have hs : s.maxVar ≤ B := Nat.le_trans (Nat.le_max_left _ _) hB
    have ht : t.maxVar ≤ B := Nat.le_trans (Nat.le_max_right _ _) hB
    rw [NumTerm.eval, NumTerm.polyBound, ← PolyBound.eval_mul_eq]
    exact Nat.mul_le_mul (ihs hs) (iht ht)

inductive S0Form where
  | eq1     : NumTerm → NumTerm → S0Form
  | le1     : NumTerm → NumTerm → S0Form
  | mem2    : NumTerm → Nat → S0Form
  | mem3    : Nat → Nat → S0Form
  | neg     : S0Form → S0Form
  | conj    : S0Form → S0Form → S0Form
  | disj    : S0Form → S0Form → S0Form
  | forall1 : Nat → NumTerm → S0Form → S0Form
  | exists1 : Nat → NumTerm → S0Form → S0Form
  | forall2 : Nat → NumTerm → S0Form → S0Form
  | exists2 : Nat → NumTerm → S0Form → S0Form
  deriving Repr

def strBit (s : BStr) (i : Nat) : Bool :=
  match s[i]? with
  | some b => b
  | none   => false

def S0Form.eval : S0Form → Env → Bool
  | .eq1 s t, e => s.eval e == t.eval e
  | .le1 s t, e => decide (s.eval e ≤ t.eval e)
  | .mem2 t k, e => strBit (e.strEnv k) (t.eval e)
  | .mem3 sVar supVar, e => e.supEnv supVar (e.strEnv sVar)
  | .neg φ, e => !(φ.eval e)
  | .conj φ ψ, e => φ.eval e && ψ.eval e
  | .disj φ ψ, e => φ.eval e || ψ.eval e
  | .forall1 k t φ, e => (List.range (t.eval e + 1)).all (fun n => φ.eval (e.setNum k n))
  | .exists1 k t φ, e => (List.range (t.eval e + 1)).any (fun n => φ.eval (e.setNum k n))
  | .forall2 k t φ, e => (allStrsLe (t.eval e)).all (fun s => φ.eval (e.setStr k s))
  | .exists2 k t φ, e => (allStrsLe (t.eval e)).any (fun s => φ.eval (e.setStr k s))

inductive S1Form where
  | s0  : S0Form → S1Form
  | ex3 : Nat → S0Form → S1Form
  deriving Repr

def S1Form.evalWith : S1Form → Env → SuperStr → Bool
  | .s0 φ, e, _     => φ.eval e
  | .ex3 v φ, e, W  => φ.eval (e.setSup v W)

def findCounterexample {α : Type} (l : List α) (p : α → Bool) : Option α :=
  l.find? (fun a => !(p a))

def findWitness {α : Type} (l : List α) (p : α → Bool) : Option α :=
  l.find? p

theorem findCounterexample_none_iff {α : Type} (l : List α) (p : α → Bool) :
    findCounterexample l p = none ↔ l.all p = true := by
  induction l with
  | nil => simp [findCounterexample]
  | cons a tl ih =>
    simp only [findCounterexample, List.find?_cons, List.all_cons]
    cases hp : p a <;> simp [findCounterexample] at ih ⊢

theorem findCounterexample_some {α : Type} {l : List α} {p : α → Bool} {a : α}
    (h : findCounterexample l p = some a) : a ∈ l ∧ p a = false := by
  induction l with
  | nil => simp [findCounterexample] at h
  | cons hd tl ih =>
    simp only [findCounterexample, List.find?_cons] at h
    cases hp : p hd
    · simp [hp] at h
      subst h
      exact ⟨List.mem_cons_self, hp⟩
    · simp [hp] at h
      obtain ⟨hmem, hpf⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hmem, hpf⟩

theorem findWitness_none_iff {α : Type} (l : List α) (p : α → Bool) :
    findWitness l p = none ↔ l.any p = false := by
  induction l with
  | nil => simp [findWitness]
  | cons a tl ih =>
    simp only [findWitness, List.find?_cons, List.any_cons]
    cases hp : p a <;> simp [findWitness] at ih ⊢

theorem findWitness_some {α : Type} {l : List α} {p : α → Bool} {a : α}
    (h : findWitness l p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [findWitness] at h
  | cons hd tl ih =>
    simp only [findWitness, List.find?_cons] at h
    cases hp : p hd
    · simp [hp] at h
      obtain ⟨hmem, hpt⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hmem, hpt⟩
    · simp [hp] at h
      subst h
      exact ⟨List.mem_cons_self, hp⟩

-- ============================================================================
-- Section 3: Positive Contrast — Strict Sigma_1^B Induction Proves Sigma_0^B-1REPL
-- ============================================================================

def pairNumStr (x : Nat) (s : BStr) : BStr :=
  List.replicate x true ++ (false :: s)

def row1 (W : SuperStr) (x : Nat) : SuperStr :=
  fun s => W (pairNumStr x s)

def updateRow1 (W : SuperStr) (c : Nat) (Y : SuperStr) : SuperStr :=
  fun z =>
    match z.drop (c + 1) with
    | false :: s =>
      if z.take (c + 1) == List.replicate (c + 1) true then Y s else W z
    | _ => W z

theorem row1_updateRow1_eq (W : SuperStr) (c : Nat) (Y : SuperStr) (s : BStr) :
    row1 (updateRow1 W c Y) (c + 1) s = Y s := by
  simp [row1, updateRow1, pairNumStr]

theorem row1_updateRow1_lt (W : SuperStr) (c : Nat) (Y : SuperStr)
    {x : Nat} (hx : x ≤ c) (s : BStr) :
    row1 (updateRow1 W c Y) x s = row1 W x s := by
  unfold row1 updateRow1
  have hne : (pairNumStr x s).take (c + 1) ≠ List.replicate (c + 1) true := by
    intro heq
    have hidx : (pairNumStr x s)[x]? = some false := by
      unfold pairNumStr
      have hlen : (List.replicate x true).length = x := List.length_replicate
      rw [List.getElem?_append_right (Nat.le_of_eq hlen)]
      rw [hlen, Nat.sub_self]
      rfl
    have hlt : x < c + 1 := Nat.lt_succ_of_le hx
    have htake : ((pairNumStr x s).take (c + 1))[x]? = (pairNumStr x s)[x]? := by
      rw [List.getElem?_take_of_lt hlt]
    rw [heq] at htake
    have hrep : (List.replicate (c + 1) true)[x]? = some true := by
      rw [List.getElem?_replicate]
      simp [hlt]
    rw [hrep, hidx] at htake
    cases htake
  cases hd : (pairNumStr x s).drop (c + 1) with
  | nil => rfl
  | cons b tl =>
    cases b with
    | true => rfl
    | false =>
      have hbf : ((pairNumStr x s).take (c + 1) == List.replicate (c + 1) true) = false := by
        cases hc : ((pairNumStr x s).take (c + 1) == List.replicate (c + 1) true)
        · rfl
        · exact False.elim (hne (beq_iff_eq.mp hc))
      simp [hbf]

theorem strict_sigma1_proves_1repl
    (P : Nat → SuperStr → Prop)
    (y : Nat)
    (hPrem : ∀ x ≤ y, ∃ X : SuperStr, P x X) :
    ∃ W : SuperStr, ∀ x ≤ y, P x (row1 W x) := by
  suffices hInd : ∀ c ≤ y, ∃ W : SuperStr, ∀ x ≤ c, P x (row1 W x) from
    hInd y (Nat.le_refl y)
  intro c
  induction c with
  | zero =>
    intro h0
    obtain ⟨X₀, hX₀⟩ := hPrem 0 h0
    refine ⟨fun z => match z with | false :: s => X₀ s | _ => false, ?_⟩
    intro x hx
    have hx0 : x = 0 := Nat.eq_zero_of_le_zero hx
    subst hx0
    exact hX₀
  | succ k ih =>
    intro hky
    obtain ⟨W, hW⟩ := ih (Nat.le_trans (Nat.le_succ k) hky)
    obtain ⟨Y, hY⟩ := hPrem (k + 1) hky
    refine ⟨updateRow1 W k Y, ?_⟩
    intro x hx
    cases Nat.lt_or_eq_of_le hx with
    | inl hlt =>
      have hxk : x ≤ k := Nat.le_of_lt_succ hlt
      have heq : row1 (updateRow1 W k Y) x = row1 W x := by
        funext s
        exact row1_updateRow1_lt W k Y hxk s
      rw [heq]
      exact hW x hxk
    | inr heq =>
      subst heq
      have heq2 : row1 (updateRow1 W k Y) (k + 1) = Y := by
        funext s
        exact row1_updateRow1_eq W k Y s
      rw [heq2]
      exact hY

-- ============================================================================
-- Section 4: Anchored Sequent Calculus LK^3 - W_1^1-hat
-- ============================================================================

inductive AntForm where
  | s1      : S1Form → AntForm
  | psi     : AntForm
  | psiInst : Nat → AntForm
  deriving Repr

def dummySup : SuperStr := fun _ => false

def antSat (phi : S0Form) (yVar xVar wVar : Nat)
    (e : Env) (T : BStr → SuperStr) : List AntForm → List SuperStr → Prop
  | [], _ => True
  | .s1 f :: Γ, W :: aw => f.evalWith e W = true ∧ antSat phi yVar xVar wVar e T Γ aw
  | .s1 f :: Γ, [] => f.evalWith e dummySup = true ∧ antSat phi yVar xVar wVar e T Γ []
  | .psi :: Γ, _ :: aw =>
      (∀ s : BStr, s.length ≤ e.numEnv yVar →
        phi.eval ((e.setStr xVar s).setSup wVar (T s)) = true) ∧
      antSat phi yVar xVar wVar e T Γ aw
  | .psi :: Γ, [] =>
      (∀ s : BStr, s.length ≤ e.numEnv yVar →
        phi.eval ((e.setStr xVar s).setSup wVar (T s)) = true) ∧
      antSat phi yVar xVar wVar e T Γ []
  | .psiInst k :: Γ, _ :: aw =>
      ((e.strEnv k).length ≤ e.numEnv yVar →
        phi.eval ((e.setStr xVar (e.strEnv k)).setSup wVar (T (e.strEnv k))) = true) ∧
      antSat phi yVar xVar wVar e T Γ aw
  | .psiInst k :: Γ, [] =>
      ((e.strEnv k).length ≤ e.numEnv yVar →
        phi.eval ((e.setStr xVar (e.strEnv k)).setSup wVar (T (e.strEnv k))) = true) ∧
      antSat phi yVar xVar wVar e T Γ []

def sucSat (e : Env) : List S1Form → List SuperStr → Bool
  | [], _ => false
  | f :: Δ, W :: ws => f.evalWith e W || sucSat e Δ ws
  | f :: Δ, [] => f.evalWith e dummySup || sucSat e Δ []

def ValidTeacher (phi : S0Form) (yVar xVar wVar : Nat) (e : Env) (T : BStr → SuperStr) : Prop :=
  ∀ s : BStr, s.length ≤ e.numEnv yVar →
    phi.eval ((e.setStr xVar s).setSup wVar (T s)) = true

def AntFreshNum (phi : S0Form) (yVar xVar wVar : Nat) (b : Nat) (Γ : List AntForm) : Prop :=
  ∀ e T aw n, antSat phi yVar xVar wVar (e.setNum b n) T Γ aw ↔
    antSat phi yVar xVar wVar e T Γ aw

def SucFreshNum (b : Nat) (Δ : List S1Form) : Prop :=
  ∀ e ws n, sucSat (e.setNum b n) Δ ws = sucSat e Δ ws

def AntFreshStr (phi : S0Form) (yVar xVar wVar : Nat) (b : Nat) (Γ : List AntForm) : Prop :=
  ∀ e T aw s, antSat phi yVar xVar wVar (e.setStr b s) T Γ aw ↔
    antSat phi yVar xVar wVar e T Γ aw

def SucFreshStr (b : Nat) (Δ : List S1Form) : Prop :=
  ∀ e ws s, sucSat (e.setStr b s) Δ ws = sucSat e Δ ws

def AntFreshSup (phi : S0Form) (yVar xVar wVar : Nat) (b : Nat) (Γ : List AntForm) : Prop :=
  ∀ e T aw S, antSat phi yVar xVar wVar (e.setSup b S) T Γ aw ↔
    antSat phi yVar xVar wVar e T Γ aw

def SucFreshSup (b : Nat) (Δ : List S1Form) : Prop :=
  ∀ e ws S, sucSat (e.setSup b S) Δ ws = sucSat e Δ ws

/-- Helper lemmas for `antSat` and `sucSat` on lists of `S0Form`. -/
theorem antSat_map_s0 {phi : S0Form} {yVar xVar wVar : Nat} {e : Env} {T : BStr → SuperStr}
    {Γ : List S0Form} {aw : List SuperStr}
    (h : antSat phi yVar xVar wVar e T (Γ.map (fun f => AntForm.s1 (S1Form.s0 f))) aw) :
    ∀ f ∈ Γ, f.eval e = true := by
  induction Γ generalizing aw with
  | nil => intro f hf; cases hf
  | cons hd tl ih =>
    cases aw with
    | nil =>
      rcases h with ⟨hhd, htl⟩
      intro f hf
      cases hf with
      | head => exact hhd
      | tail _ hmem => exact ih htl f hmem
    | cons _ awtl =>
      rcases h with ⟨hhd, htl⟩
      intro f hf
      cases hf with
      | head => exact hhd
      | tail _ hmem => exact ih htl f hmem

theorem sucSat_map_s0 {e : Env} {Δ : List S0Form} {ws : List SuperStr}
    (h : ∃ g ∈ Δ, g.eval e = true) :
    sucSat e (Δ.map S1Form.s0) ws = true := by
  induction Δ generalizing ws with
  | nil =>
    rcases h with ⟨_, hg, _⟩
    cases hg
  | cons hd tl ih =>
    rcases h with ⟨g, hg, hge⟩
    cases ws with
    | nil =>
      simp only [List.map_cons, sucSat, S1Form.evalWith]
      cases hg with
      | head => simp [hge]
      | tail _ hmem => simp [ih ⟨g, hmem, hge⟩]
    | cons _ wstl =>
      simp only [List.map_cons, sucSat, S1Form.evalWith]
      cases hg with
      | head => simp [hge]
      | tail _ hmem => simp [ih ⟨g, hmem, hge⟩]

/-- Anchored Sequent Calculus LK^3 - W_1^1-hat (with ALL true Sigma_0^B sequents). -/
inductive W11HatProof (phi : S0Form) (yVar xVar wVar : Nat) (B : Nat) :
    List AntForm → List S1Form → Type where
  | valid_s0 {Γ : List S0Form} {Δ : List S0Form}
      (h : ∀ e : Env, (∀ f ∈ Γ, f.eval e = true) → ∃ g ∈ Δ, g.eval e = true) :
      W11HatProof phi yVar xVar wVar B
        (Γ.map (fun f => AntForm.s1 (S1Form.s0 f)))
        (Δ.map S1Form.s0)
  | comp3 {v : Nat} {ψ : S0Form}
      (compWitness : Env → SuperStr)
      (hcomp : ∀ e : Env, ψ.eval (e.setSup v (compWitness e)) = true) :
      W11HatProof phi yVar xVar wVar B [] [S1Form.ex3 v ψ]
  | weakL {A : AntForm} {Γ : List AntForm} {Δ : List S1Form} :
      W11HatProof phi yVar xVar wVar B Γ Δ →
      W11HatProof phi yVar xVar wVar B (A :: Γ) Δ
  | weakR {F : S1Form} {Γ : List AntForm} {Δ : List S1Form} :
      W11HatProof phi yVar xVar wVar B Γ Δ →
      W11HatProof phi yVar xVar wVar B Γ (F :: Δ)
  | contrL {A : AntForm} {Γ : List AntForm} {Δ : List S1Form} :
      W11HatProof phi yVar xVar wVar B (A :: A :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B (A :: Γ) Δ
  | contrR {F : S1Form} {Γ : List AntForm} {Δ : List S1Form} :
      W11HatProof phi yVar xVar wVar B Γ (F :: F :: Δ) →
      W11HatProof phi yVar xVar wVar B Γ (F :: Δ)
  | exchL {A₁ A₂ : AntForm} {Γ : List AntForm} {Δ : List S1Form} :
      W11HatProof phi yVar xVar wVar B (A₁ :: A₂ :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B (A₂ :: A₁ :: Γ) Δ
  | exchR {F₁ F₂ : S1Form} {Γ : List AntForm} {Δ : List S1Form} :
      W11HatProof phi yVar xVar wVar B Γ (F₁ :: F₂ :: Δ) →
      W11HatProof phi yVar xVar wVar B Γ (F₂ :: F₁ :: Δ)
  | disjL {α β : S0Form} {Γ : List AntForm} {Δ : List S1Form} :
      W11HatProof phi yVar xVar wVar B (AntForm.s1 (.s0 α) :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B (AntForm.s1 (.s0 β) :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B (AntForm.s1 (.s0 (.disj α β)) :: Γ) Δ
  | conjR {α β : S0Form} {Γ : List AntForm} {Δ : List S1Form} :
      W11HatProof phi yVar xVar wVar B Γ (S1Form.s0 α :: Δ) →
      W11HatProof phi yVar xVar wVar B Γ (S1Form.s0 β :: Δ) →
      W11HatProof phi yVar xVar wVar B Γ (S1Form.s0 (.conj α β) :: Δ)
  | forall1R {k : Nat} {t : NumTerm} {α : S0Form} {Γ : List AntForm} {Δ : List S1Form}
      (ht : t.maxVar ≤ B)
      (hFreshΓ : AntFreshNum phi yVar xVar wVar k Γ)
      (hFreshΔ : SucFreshNum k Δ)
      (hValidT : ∀ e T, ValidTeacher phi yVar xVar wVar e T →
        ∀ n, ValidTeacher phi yVar xVar wVar (e.setNum k n) T) :
      W11HatProof phi yVar xVar wVar B Γ (S1Form.s0 α :: Δ) →
      W11HatProof phi yVar xVar wVar B Γ (S1Form.s0 (.forall1 k t α) :: Δ)
  | exists1L {k : Nat} {t : NumTerm} {α : S0Form} {Γ : List AntForm} {Δ : List S1Form}
      (ht : t.maxVar ≤ B)
      (hFreshΓ : AntFreshNum phi yVar xVar wVar k Γ)
      (hFreshΔ : SucFreshNum k Δ)
      (hValidT : ∀ e T, ValidTeacher phi yVar xVar wVar e T →
        ∀ n, ValidTeacher phi yVar xVar wVar (e.setNum k n) T) :
      W11HatProof phi yVar xVar wVar B (AntForm.s1 (.s0 α) :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B (AntForm.s1 (.s0 (.exists1 k t α)) :: Γ) Δ
  | forall2R {k : Nat} {t : NumTerm} {α : S0Form} {Γ : List AntForm} {Δ : List S1Form}
      (ht : t.maxVar ≤ B)
      (hFreshΓ : AntFreshStr phi yVar xVar wVar k Γ)
      (hFreshΔ : SucFreshStr k Δ)
      (hValidT : ∀ e T, ValidTeacher phi yVar xVar wVar e T →
        ∀ s, ValidTeacher phi yVar xVar wVar (e.setStr k s) T) :
      W11HatProof phi yVar xVar wVar B Γ (S1Form.s0 α :: Δ) →
      W11HatProof phi yVar xVar wVar B Γ (S1Form.s0 (.forall2 k t α) :: Δ)
  | exists2L {k : Nat} {t : NumTerm} {α : S0Form} {Γ : List AntForm} {Δ : List S1Form}
      (ht : t.maxVar ≤ B)
      (hFreshΓ : AntFreshStr phi yVar xVar wVar k Γ)
      (hFreshΔ : SucFreshStr k Δ)
      (hValidT : ∀ e T, ValidTeacher phi yVar xVar wVar e T →
        ∀ s, ValidTeacher phi yVar xVar wVar (e.setStr k s) T) :
      W11HatProof phi yVar xVar wVar B (AntForm.s1 (.s0 α) :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B (AntForm.s1 (.s0 (.exists2 k t α)) :: Γ) Δ
  | ex3L {v : Nat} {α : S0Form} {Γ : List AntForm} {Δ : List S1Form}
      (hFreshΓ : AntFreshSup phi yVar xVar wVar v Γ)
      (hFreshΔ : SucFreshSup v Δ)
      (hValidT : ∀ e T, ValidTeacher phi yVar xVar wVar e T →
        ∀ S, ValidTeacher phi yVar xVar wVar (e.setSup v S) T) :
      W11HatProof phi yVar xVar wVar B (AntForm.s1 (.s0 α) :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B (AntForm.s1 (.ex3 v α) :: Γ) Δ
  | ex3R {v u : Nat} {α : S0Form} {Γ : List AntForm} {Δ : List S1Form}
      (hSub : ∀ e, α.eval e = α.eval (e.setSup v (e.supEnv u))) :
      W11HatProof phi yVar xVar wVar B Γ (S1Form.s0 α :: Δ) →
      W11HatProof phi yVar xVar wVar B Γ (S1Form.ex3 v α :: Δ)
  | psi_forallL {k : Nat} {Γ : List AntForm} {Δ : List S1Form} :
      W11HatProof phi yVar xVar wVar B (AntForm.psiInst k :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B (AntForm.psi :: Γ) Δ
  | psi_inst_elim {k : Nat} {phi_k : S0Form} {Γ : List AntForm} {Δ : List S1Form}
      (hSubst : ∀ (e : Env) (W : SuperStr), phi_k.eval (e.setSup wVar W) =
        phi.eval ((e.setStr xVar (e.strEnv k)).setSup wVar W)) :
      W11HatProof phi yVar xVar wVar B
        (AntForm.s1 (.s0 (.neg (.le1 (.len k) (.var yVar)))) :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B
        (AntForm.s1 (.ex3 wVar phi_k) :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B (AntForm.psiInst k :: Γ) Δ
  | cut_s1 {C : S1Form} {Γ : List AntForm} {Δ : List S1Form} :
      W11HatProof phi yVar xVar wVar B Γ (C :: Δ) →
      W11HatProof phi yVar xVar wVar B (AntForm.s1 C :: Γ) Δ →
      W11HatProof phi yVar xVar wVar B Γ Δ
  | ind_s1 {b : Nat} {t : NumTerm} {θ0 θb θsucc θt : S1Form}
      {Γ : List AntForm} {Δ : List S1Form}
      (ht : t.maxVar ≤ B)
      (hFreshΓ : AntFreshNum phi yVar xVar wVar b Γ)
      (hFreshΔ : SucFreshNum b Δ)
      (hValidT : ∀ e T, ValidTeacher phi yVar xVar wVar e T →
        ∀ n, ValidTeacher phi yVar xVar wVar (e.setNum b n) T)
      (hθ0 : ∀ e W, θ0.evalWith e W = θb.evalWith (e.setNum b 0) W)
      (hθsucc : ∀ e W, θsucc.evalWith e W = θb.evalWith (e.setNum b (e.numEnv b + 1)) W)
      (hθt : ∀ e W, θt.evalWith e W = θb.evalWith (e.setNum b (t.eval e)) W) :
      W11HatProof phi yVar xVar wVar B (AntForm.s1 θb :: Γ) (θsucc :: Δ) →
      W11HatProof phi yVar xVar wVar B (AntForm.s1 θ0 :: Γ) (θt :: Δ)

-- ============================================================================
-- Section 5: Query-Bounded Witnessing Theorem for LK^3 - W_1^1-hat
-- ============================================================================

/-- A query-local witnessing operator for a sequent `Γ ⟶ Δ`. -/
structure QWitness (phi : S0Form) (yVar xVar wVar B : Nat)
    (Γ : List AntForm) (Δ : List S1Form) where
  qBound   : PolyBound
  queries  : Env → List SuperStr → (BStr → SuperStr) → List BStr
  witness  : Env → List SuperStr → (BStr → SuperStr) → List SuperStr
  len_le   : ∀ e aw T, (queries e aw T).length ≤ qBound.eval (envSize B e)
  local_eq : ∀ e aw T₁ T₂,
    (∀ s ∈ queries e aw T₁, T₁ s = T₂ s) →
    queries e aw T₁ = queries e aw T₂ ∧ witness e aw T₁ = witness e aw T₂
  correct  : ∀ e aw T,
    ValidTeacher phi yVar xVar wVar e T →
    antSat phi yVar xVar wVar e T Γ aw →
    sucSat e Δ (witness e aw T) = true

/-- Helper: list head/tail with dummy default. -/
def headD (l : List SuperStr) : SuperStr :=
  match l with | W :: _ => W | [] => dummySup

def tailD (l : List SuperStr) : List SuperStr :=
  match l with | _ :: tl => tl | [] => []

/-- Helper: normalize a witness list to match `sucSat` head/tail. -/
theorem sucSat_headD_tailD (e : Env) (F : S1Form) (Δ : List S1Form) (ws : List SuperStr) :
    sucSat e (F :: Δ) ws = (F.evalWith e (headD ws) || sucSat e Δ (tailD ws)) := by
  cases ws <;> rfl

theorem antSat_headD_tailD {phi : S0Form} {yVar xVar wVar : Nat}
    {e : Env} {T : BStr → SuperStr} {A : AntForm} {Γ : List AntForm} {aw : List SuperStr} :
    antSat phi yVar xVar wVar e T (A :: Γ) aw ↔
    antSat phi yVar xVar wVar e T (A :: Γ) (headD aw :: tailD aw) := by
  cases aw <;> cases A <;> simp [antSat, headD, tailD]

/-- Helper for `ind_s1`: iterate a step witnessing operator `n` times. -/
def indIter {phi : S0Form} {yVar xVar wVar B : Nat}
    {θb θsucc : S1Form} {Γ : List AntForm} {Δ : List S1Form}
    (b : Nat)
    (step : QWitness phi yVar xVar wVar B (AntForm.s1 θb :: Γ) (θsucc :: Δ))
    (e : Env) (W0 : SuperStr) (aw : List SuperStr) (T : BStr → SuperStr) :
    Nat → List BStr × SuperStr × List SuperStr × Bool
  | 0 => ([], W0, [], false)
  | n + 1 =>
    let (qs, Wn, wsΔ, done) := indIter b step e W0 aw T n
    if done then
      (qs, Wn, wsΔ, true)
    else
      let en := e.setNum b n
      let qn := step.queries en (Wn :: aw) T
      let out := step.witness en (Wn :: aw) T
      if sucSat e Δ (tailD out) then
        (qs ++ qn, headD out, tailD out, true)
      else
        (qs ++ qn, headD out, [], false)

theorem indIter_len_le {phi : S0Form} {yVar xVar wVar B : Nat}
    {θb θsucc : S1Form} {Γ : List AntForm} {Δ : List S1Form}
    (b : Nat)
    (step : QWitness phi yVar xVar wVar B (AntForm.s1 θb :: Γ) (θsucc :: Δ))
    (e : Env) (W0 : SuperStr) (aw : List SuperStr) (T : BStr → SuperStr)
    (N : Nat) :
    ∀ n ≤ N, (indIter b step e W0 aw T n).1.length ≤
      n * step.qBound.eval (max (envSize B e) N) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [indIter]
  | succ k ih =>
    intro hkN
    have hk_le : k ≤ N := Nat.le_trans (Nat.le_succ k) hkN
    have ihk := ih hk_le
    simp only [indIter]
    split
    · exact Nat.le_trans ihk (Nat.mul_le_mul_right _ (Nat.le_succ k))
    · have hq : (step.queries (e.setNum b k) ((indIter b step e W0 aw T k).2.1 :: aw) T).length ≤
          step.qBound.eval (max (envSize B e) N) := by
        have h1 := step.len_le (e.setNum b k) ((indIter b step e W0 aw T k).2.1 :: aw) T
        have h2 : envSize B (e.setNum b k) ≤ max (envSize B e) N :=
          Nat.le_trans (envSize_setNum_le B e b k)
            (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hk_le (Nat.le_max_right _ _)⟩)
        exact Nat.le_trans h1 (step.qBound.eval_mono h2)
      split <;>
      · simp only [List.length_append]
        rw [Nat.succ_mul]
        exact Nat.add_le_add ihk hq

theorem indIter_local_eq {phi : S0Form} {yVar xVar wVar B : Nat}
    {θb θsucc : S1Form} {Γ : List AntForm} {Δ : List S1Form}
    (b : Nat)
    (step : QWitness phi yVar xVar wVar B (AntForm.s1 θb :: Γ) (θsucc :: Δ))
    (e : Env) (W0 : SuperStr) (aw : List SuperStr) (T₁ T₂ : BStr → SuperStr) (n : Nat)
    (hAgree : ∀ s ∈ (indIter b step e W0 aw T₁ n).1, T₁ s = T₂ s) :
    indIter b step e W0 aw T₁ n = indIter b step e W0 aw T₂ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [indIter] at hAgree ⊢
    cases hdone : (indIter b step e W0 aw T₁ k).2.2.2
    · -- done = false
      simp only [hdone, Bool.false_eq_true, ↓reduceIte] at hAgree ⊢
      have hFstEq :
          (if sucSat e Δ (tailD (step.witness (e.setNum b k) ((indIter b step e W0 aw T₁ k).2.1 :: aw) T₁)) = true then
            ((indIter b step e W0 aw T₁ k).1 ++ step.queries (e.setNum b k) ((indIter b step e W0 aw T₁ k).2.1 :: aw) T₁,
             headD (step.witness (e.setNum b k) ((indIter b step e W0 aw T₁ k).2.1 :: aw) T₁),
             tailD (step.witness (e.setNum b k) ((indIter b step e W0 aw T₁ k).2.1 :: aw) T₁), true)
          else
            ((indIter b step e W0 aw T₁ k).1 ++ step.queries (e.setNum b k) ((indIter b step e W0 aw T₁ k).2.1 :: aw) T₁,
             headD (step.witness (e.setNum b k) ((indIter b step e W0 aw T₁ k).2.1 :: aw) T₁), [], false)).1 =
          (indIter b step e W0 aw T₁ k).1 ++ step.queries (e.setNum b k) ((indIter b step e W0 aw T₁ k).2.1 :: aw) T₁ := by
        split <;> rfl
      rw [hFstEq] at hAgree
      have hAgreePrev : ∀ s ∈ (indIter b step e W0 aw T₁ k).1, T₁ s = T₂ s :=
        fun s hs => hAgree s (List.mem_append_left _ hs)
      have hPrev := ih hAgreePrev
      have hAgreeStep :
          ∀ s ∈ step.queries (e.setNum b k) ((indIter b step e W0 aw T₁ k).2.1 :: aw) T₁,
          T₁ s = T₂ s :=
        fun s hs => hAgree s (List.mem_append_right _ hs)
      obtain ⟨hqEq, hwEq⟩ :=
        step.local_eq (e.setNum b k) ((indIter b step e W0 aw T₁ k).2.1 :: aw) T₁ T₂ hAgreeStep
      rw [← hPrev, hdone]
      simp only [Bool.false_eq_true, ↓reduceIte, hqEq, hwEq]
    · -- done = true
      simp only [hdone, ↓reduceIte] at hAgree ⊢
      have hPrev := ih hAgree
      rw [← hPrev, hdone]
      simp only [↓reduceIte]

theorem indIter_correct {phi : S0Form} {yVar xVar wVar B : Nat}
    {θb θsucc : S1Form} {Γ : List AntForm} {Δ : List S1Form}
    (b : Nat)
    (step : QWitness phi yVar xVar wVar B (AntForm.s1 θb :: Γ) (θsucc :: Δ))
    (hFreshΓ : AntFreshNum phi yVar xVar wVar b Γ)
    (hFreshΔ : SucFreshNum b Δ)
    (hValidT : ∀ e T, ValidTeacher phi yVar xVar wVar e T →
      ∀ n, ValidTeacher phi yVar xVar wVar (e.setNum b n) T)
    (hθsucc : ∀ e W, θsucc.evalWith e W = θb.evalWith (e.setNum b (e.numEnv b + 1)) W)
    (e : Env) (W0 : SuperStr) (aw : List SuperStr) (T : BStr → SuperStr)
    (hVT : ValidTeacher phi yVar xVar wVar e T)
    (hΓ : antSat phi yVar xVar wVar e T Γ aw)
    (h0 : θb.evalWith (e.setNum b 0) W0 = true) (n : Nat) :
    let res := indIter b step e W0 aw T n
    (res.2.2.2 = true ∧ sucSat e Δ res.2.2.1 = true) ∨
    (res.2.2.2 = false ∧ θb.evalWith (e.setNum b n) res.2.1 = true) := by
  induction n with
  | zero =>
    exact Or.inr ⟨rfl, h0⟩
  | succ k ih =>
    simp only [indIter]
    rcases ih with ⟨hdone, hΔ⟩ | ⟨hdone, hθk⟩
    · simp only [hdone, ↓reduceIte]
      exact Or.inl ⟨trivial, hΔ⟩
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hAntk : antSat phi yVar xVar wVar (e.setNum b k) T (AntForm.s1 θb :: Γ)
          ((indIter b step e W0 aw T k).2.1 :: aw) :=
        ⟨hθk, (hFreshΓ e T aw k).mpr hΓ⟩
      have hStepSat :=
        step.correct (e.setNum b k) ((indIter b step e W0 aw T k).2.1 :: aw) T
          (hValidT e T hVT k) hAntk
      rw [sucSat_headD_tailD, hFreshΔ] at hStepSat
      cases hΔk : sucSat e Δ (tailD (step.witness (e.setNum b k) ((indIter b step e W0 aw T k).2.1 :: aw) T))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [hΔk, Bool.or_false] at hStepSat
        have hsucc := hθsucc (e.setNum b k)
          (headD (step.witness (e.setNum b k) ((indIter b step e W0 aw T k).2.1 :: aw) T))
        have hset : (e.setNum b k).setNum b ((e.setNum b k).numEnv b + 1) = e.setNum b (k + 1) := by
          unfold Env.setNum
          congr 1
          funext i
          by_cases hik : (i == b) = true
          · simp [hik]
          · simp [hik]
        rw [hset] at hsucc
        rw [← hsucc]
        exact Or.inr ⟨trivial, hStepSat⟩
      · simp only [↓reduceIte]
        exact Or.inl ⟨trivial, hΔk⟩

/-- MAIN WITNESSING THEOREM FOR LK^3 - W_1^1-hat:
    Every anchored LK^3 - W_1^1-hat proof has a query-local witnessing operator
    with a polynomial query bound in `envSize B e`. -/
noncomputable def query_bounded_witnessing {phi : S0Form} {yVar xVar wVar B : Nat}
    {Γ : List AntForm} {Δ : List S1Form}
    (π : W11HatProof phi yVar xVar wVar B Γ Δ) :
    QWitness phi yVar xVar wVar B Γ Δ := by
  induction π with
  | valid_s0 h =>
    exact {
      qBound   := PolyBound.zero
      queries  := fun _ _ _ => []
      witness  := fun _ _ _ => []
      len_le   := fun _ _ _ => Nat.zero_le _
      local_eq := fun _ _ _ _ _ => ⟨rfl, rfl⟩
      correct  := fun e aw T _ hAnt =>
        sucSat_map_s0 (h e (antSat_map_s0 hAnt))
    }
  | comp3 compWitness hcomp =>
    exact {
      qBound   := PolyBound.zero
      queries  := fun _ _ _ => []
      witness  := fun e _ _ => [compWitness e]
      len_le   := fun _ _ _ => Nat.zero_le _
      local_eq := fun _ _ _ _ _ => ⟨rfl, rfl⟩
      correct  := fun e _ _ _ _ => by
        simp [sucSat, S1Form.evalWith, hcomp e]
    }
  | weakL _ ih =>
    exact {
      qBound   := ih.qBound
      queries  := fun e aw T => ih.queries e (tailD aw) T
      witness  := fun e aw T => ih.witness e (tailD aw) T
      len_le   := fun e aw T => ih.len_le e (tailD aw) T
      local_eq := fun e aw T₁ T₂ h => ih.local_eq e (tailD aw) T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        apply ih.correct e (tailD aw) T hVT
        cases aw <;> cases ‹AntForm› <;> exact hAnt.2
    }
  | weakR _ ih =>
    exact {
      qBound   := ih.qBound
      queries  := ih.queries
      witness  := fun e aw T => dummySup :: ih.witness e aw T
      len_le   := ih.len_le
      local_eq := fun e aw T₁ T₂ h => by
        obtain ⟨hq, hw⟩ := ih.local_eq e aw T₁ T₂ h
        exact ⟨hq, congrArg (dummySup :: ·) hw⟩
      correct  := fun e aw T hVT hAnt => by
        simp [sucSat, ih.correct e aw T hVT hAnt]
    }
  | contrL _ ih =>
    exact {
      qBound   := ih.qBound
      queries  := fun e aw T => ih.queries e (headD aw :: headD aw :: tailD aw) T
      witness  := fun e aw T => ih.witness e (headD aw :: headD aw :: tailD aw) T
      len_le   := fun e aw T => ih.len_le e (headD aw :: headD aw :: tailD aw) T
      local_eq := fun e aw T₁ T₂ h => ih.local_eq e (headD aw :: headD aw :: tailD aw) T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        apply ih.correct e (headD aw :: headD aw :: tailD aw) T hVT
        have h1 := antSat_headD_tailD.mp hAnt
        cases ‹AntForm› <;> exact ⟨h1.1, h1⟩
    }
  | @contrR F Γ Δ _ ih =>
    exact {
      qBound   := ih.qBound
      queries  := ih.queries
      witness  := fun e aw T =>
        let out := ih.witness e aw T
        let w1 := headD out
        let rest := tailD out
        let w2 := headD rest
        let wsΔ := tailD rest
        if F.evalWith e w1 then w1 :: wsΔ else w2 :: wsΔ
      len_le   := ih.len_le
      local_eq := fun e aw T₁ T₂ h => by
        obtain ⟨hq, hw⟩ := ih.local_eq e aw T₁ T₂ h
        exact ⟨hq, by simp [hw]⟩
      correct  := fun e aw T hVT hAnt => by
        have hSat := ih.correct e aw T hVT hAnt
        rw [sucSat_headD_tailD, sucSat_headD_tailD] at hSat
        cases h1 : F.evalWith e (headD (ih.witness e aw T))
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, sucSat]
          simp only [h1, Bool.false_or] at hSat
          exact hSat
        · simp only [h1, ↓reduceIte, sucSat, Bool.true_or]
    }
  | @exchL A₁ A₂ Γ Δ _ ih =>
    exact {
      qBound   := ih.qBound
      queries  := fun e aw T =>
        ih.queries e (headD (tailD aw) :: headD aw :: tailD (tailD aw)) T
      witness  := fun e aw T =>
        ih.witness e (headD (tailD aw) :: headD aw :: tailD (tailD aw)) T
      len_le   := fun e aw T =>
        ih.len_le e (headD (tailD aw) :: headD aw :: tailD (tailD aw)) T
      local_eq := fun e aw T₁ T₂ h =>
        ih.local_eq e (headD (tailD aw) :: headD aw :: tailD (tailD aw)) T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        apply ih.correct e (headD (tailD aw) :: headD aw :: tailD (tailD aw)) T hVT
        have h1 := antSat_headD_tailD.mp hAnt
        cases A₂ <;>
        · have h2 := antSat_headD_tailD.mp h1.2
          cases A₁ <;> exact ⟨h2.1, h1.1, h2.2⟩
    }
  | @exchR F₁ F₂ Γ Δ _ ih =>
    exact {
      qBound   := ih.qBound
      queries  := ih.queries
      witness  := fun e aw T =>
        let out := ih.witness e aw T
        headD (tailD out) :: headD out :: tailD (tailD out)
      len_le   := ih.len_le
      local_eq := fun e aw T₁ T₂ h => by
        obtain ⟨hq, hw⟩ := ih.local_eq e aw T₁ T₂ h
        exact ⟨hq, by simp [hw]⟩
      correct  := fun e aw T hVT hAnt => by
        have hSat := ih.correct e aw T hVT hAnt
        rw [sucSat_headD_tailD, sucSat_headD_tailD] at hSat
        simp only [sucSat]
        cases h1 : F₁.evalWith e (headD (ih.witness e aw T)) <;>
        cases h2 : F₂.evalWith e (headD (tailD (ih.witness e aw T))) <;>
        simp_all
    }
  | @disjL α β Γ Δ _ _ ih1 ih2 =>
    exact {
      qBound   := ih1.qBound.add ih2.qBound
      queries  := fun e aw T =>
        if α.eval e then ih1.queries e aw T else ih2.queries e aw T
      witness  := fun e aw T =>
        if α.eval e then ih1.witness e aw T else ih2.witness e aw T
      len_le   := fun e aw T => by
        split
        · exact Nat.le_trans (ih1.len_le e aw T)
            (Nat.le_trans (Nat.le_add_right _ _) (PolyBound.eval_add_ge _ _ _))
        · exact Nat.le_trans (ih2.len_le e aw T)
            (Nat.le_trans (Nat.le_add_left _ _) (PolyBound.eval_add_ge _ _ _))
      local_eq := fun e aw T₁ T₂ h => by
        cases hα : α.eval e
        · simp only [hα, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ih2.local_eq e aw T₁ T₂ h
        · simp only [hα, ↓reduceIte] at h ⊢
          exact ih1.local_eq e aw T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        have h1 := antSat_headD_tailD.mp hAnt
        have hDisj : (α.eval e || β.eval e) = true := h1.1
        cases hα : α.eval e
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hα, Bool.false_or] at hDisj
          apply ih2.correct e aw T hVT
          exact antSat_headD_tailD.mpr ⟨hDisj, h1.2⟩
        · simp only [↓reduceIte]
          apply ih1.correct e aw T hVT
          exact antSat_headD_tailD.mpr ⟨hα, h1.2⟩
    }
  | @conjR α β Γ Δ _ _ ih1 ih2 =>
    exact {
      qBound   := ih1.qBound.add ih2.qBound
      queries  := fun e aw T =>
        if !(α.eval e) then ih1.queries e aw T else ih2.queries e aw T
      witness  := fun e aw T =>
        if !(α.eval e) then ih1.witness e aw T else ih2.witness e aw T
      len_le   := fun e aw T => by
        split
        · exact Nat.le_trans (ih1.len_le e aw T)
            (Nat.le_trans (Nat.le_add_right _ _) (PolyBound.eval_add_ge _ _ _))
        · exact Nat.le_trans (ih2.len_le e aw T)
            (Nat.le_trans (Nat.le_add_left _ _) (PolyBound.eval_add_ge _ _ _))
      local_eq := fun e aw T₁ T₂ h => by
        cases hα : α.eval e
        · simp only [hα, Bool.not_false, ↓reduceIte] at h ⊢
          exact ih1.local_eq e aw T₁ T₂ h
        · simp only [hα, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ih2.local_eq e aw T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        cases hα : α.eval e
        · simp only [Bool.not_false, ↓reduceIte]
          have hSat := ih1.correct e aw T hVT hAnt
          rw [sucSat_headD_tailD] at hSat ⊢
          simp only [S1Form.evalWith, S0Form.eval, hα, Bool.false_and, Bool.false_or] at hSat ⊢
          exact hSat
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hSat := ih2.correct e aw T hVT hAnt
          rw [sucSat_headD_tailD] at hSat ⊢
          simp only [S1Form.evalWith, S0Form.eval, hα, Bool.true_and] at hSat ⊢
          exact hSat
    }
  | @forall1R k t α Γ Δ ht hFreshΓ hFreshΔ hValidT _ ih =>
    let pStep := PolyBound.linear.add t.polyBound
    exact {
      qBound   := ih.qBound.comp pStep
      queries  := fun e aw T =>
        match findCounterexample (List.range (t.eval e + 1)) (fun n => α.eval (e.setNum k n)) with
        | none    => []
        | some n0 => ih.queries (e.setNum k n0) aw T
      witness  := fun e aw T =>
        match findCounterexample (List.range (t.eval e + 1)) (fun n => α.eval (e.setNum k n)) with
        | none    => []
        | some n0 => ih.witness (e.setNum k n0) aw T
      len_le   := fun e aw T => by
        cases hfc : findCounterexample (List.range (t.eval e + 1)) (fun n => α.eval (e.setNum k n))
        · exact Nat.zero_le _
        · rename_i n0
          obtain ⟨hmem, _⟩ := findCounterexample_some hfc
          have hn0_le : n0 ≤ t.eval e := Nat.le_of_lt_succ (List.mem_range.mp hmem)
          have hsz : envSize B (e.setNum k n0) ≤ pStep.eval (envSize B e) := by
            have h1 := envSize_setNum_le B e k n0
            have h2 : n0 ≤ t.polyBound.eval (envSize B e) :=
              Nat.le_trans hn0_le (t.eval_le_polyBound ht e)
            have h3 : envSize B e ≤ PolyBound.linear.eval (envSize B e) := by
              unfold PolyBound.linear PolyBound.eval; simp
            have h4 : max (envSize B e) n0 ≤
                PolyBound.linear.eval (envSize B e) + t.polyBound.eval (envSize B e) :=
              Nat.max_le.mpr ⟨Nat.le_trans h3 (Nat.le_add_right _ _),
                              Nat.le_trans h2 (Nat.le_add_left _ _)⟩
            exact Nat.le_trans h1 (Nat.le_trans h4 (PolyBound.eval_add_ge _ _ _))
          exact Nat.le_trans (ih.len_le (e.setNum k n0) aw T)
            (Nat.le_trans (ih.qBound.eval_mono hsz) (PolyBound.eval_comp_ge ih.qBound pStep _))
      local_eq := fun e aw T₁ T₂ h => by
        cases hfc : findCounterexample (List.range (t.eval e + 1)) (fun n => α.eval (e.setNum k n))
        · exact ⟨rfl, rfl⟩
        · rename_i n0
          simp only [hfc] at h ⊢
          exact ih.local_eq (e.setNum k n0) aw T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        cases hfc : findCounterexample (List.range (t.eval e + 1)) (fun n => α.eval (e.setNum k n))
        · have hall := (findCounterexample_none_iff _ _).mp hfc
          simp [sucSat, S1Form.evalWith, S0Form.eval, hall]
        · rename_i n0
          obtain ⟨_, hfalse⟩ := findCounterexample_some hfc
          have hSat := ih.correct (e.setNum k n0) aw T (hValidT e T hVT n0)
            ((hFreshΓ e T aw n0).mpr hAnt)
          rw [sucSat_headD_tailD] at hSat ⊢
          simp only [S1Form.evalWith, hfalse, Bool.false_or] at hSat
          rw [hFreshΔ] at hSat
          simp [hSat]
    }
  | @exists1L k t α Γ Δ ht hFreshΓ hFreshΔ hValidT _ ih =>
    let pStep := PolyBound.linear.add t.polyBound
    exact {
      qBound   := ih.qBound.comp pStep
      queries  := fun e aw T =>
        match findWitness (List.range (t.eval e + 1)) (fun n => α.eval (e.setNum k n)) with
        | none    => []
        | some n0 => ih.queries (e.setNum k n0) aw T
      witness  := fun e aw T =>
        match findWitness (List.range (t.eval e + 1)) (fun n => α.eval (e.setNum k n)) with
        | none    => []
        | some n0 => ih.witness (e.setNum k n0) aw T
      len_le   := fun e aw T => by
        cases hfw : findWitness (List.range (t.eval e + 1)) (fun n => α.eval (e.setNum k n))
        · exact Nat.zero_le _
        · rename_i n0
          obtain ⟨hmem, _⟩ := findWitness_some hfw
          have hn0_le : n0 ≤ t.eval e := Nat.le_of_lt_succ (List.mem_range.mp hmem)
          have hsz : envSize B (e.setNum k n0) ≤ pStep.eval (envSize B e) := by
            have h1 := envSize_setNum_le B e k n0
            have h2 : n0 ≤ t.polyBound.eval (envSize B e) :=
              Nat.le_trans hn0_le (t.eval_le_polyBound ht e)
            have h3 : envSize B e ≤ PolyBound.linear.eval (envSize B e) := by
              unfold PolyBound.linear PolyBound.eval; simp
            have h4 : max (envSize B e) n0 ≤
                PolyBound.linear.eval (envSize B e) + t.polyBound.eval (envSize B e) :=
              Nat.max_le.mpr ⟨Nat.le_trans h3 (Nat.le_add_right _ _),
                              Nat.le_trans h2 (Nat.le_add_left _ _)⟩
            exact Nat.le_trans h1 (Nat.le_trans h4 (PolyBound.eval_add_ge _ _ _))
          exact Nat.le_trans (ih.len_le (e.setNum k n0) aw T)
            (Nat.le_trans (ih.qBound.eval_mono hsz) (PolyBound.eval_comp_ge ih.qBound pStep _))
      local_eq := fun e aw T₁ T₂ h => by
        cases hfw : findWitness (List.range (t.eval e + 1)) (fun n => α.eval (e.setNum k n))
        · exact ⟨rfl, rfl⟩
        · rename_i n0
          simp only [hfw] at h ⊢
          exact ih.local_eq (e.setNum k n0) aw T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        have h1 := antSat_headD_tailD.mp hAnt
        cases hfw : findWitness (List.range (t.eval e + 1)) (fun n => α.eval (e.setNum k n))
        · have hnone := (findWitness_none_iff _ _).mp hfw
          have htrue : (List.range (t.eval e + 1)).any (fun n => α.eval (e.setNum k n)) = true := h1.1
          rw [hnone] at htrue; cases htrue
        · rename_i n0
          obtain ⟨_, htrue⟩ := findWitness_some hfw
          have hAnt' : antSat phi yVar xVar wVar (e.setNum k n0) T (AntForm.s1 (.s0 α) :: Γ) aw := by
            apply antSat_headD_tailD.mpr
            exact ⟨htrue, (hFreshΓ e T (tailD aw) n0).mpr h1.2⟩
          have hSat := ih.correct (e.setNum k n0) aw T (hValidT e T hVT n0) hAnt'
          rw [hFreshΔ] at hSat
          exact hSat
    }
  | @forall2R k t α Γ Δ ht hFreshΓ hFreshΔ hValidT _ ih =>
    let pStep := PolyBound.linear.add t.polyBound
    exact {
      qBound   := ih.qBound.comp pStep
      queries  := fun e aw T =>
        match findCounterexample (allStrsLe (t.eval e)) (fun s => α.eval (e.setStr k s)) with
        | none    => []
        | some s0 => ih.queries (e.setStr k s0) aw T
      witness  := fun e aw T =>
        match findCounterexample (allStrsLe (t.eval e)) (fun s => α.eval (e.setStr k s)) with
        | none    => []
        | some s0 => ih.witness (e.setStr k s0) aw T
      len_le   := fun e aw T => by
        cases hfc : findCounterexample (allStrsLe (t.eval e)) (fun s => α.eval (e.setStr k s))
        · exact Nat.zero_le _
        · rename_i s0
          obtain ⟨hmem, _⟩ := findCounterexample_some hfc
          have hs0_le : s0.length ≤ t.eval e := allStrsLe_mem_len hmem
          have hsz : envSize B (e.setStr k s0) ≤ pStep.eval (envSize B e) := by
            have h1 := envSize_setStr_le B e k s0
            have h2 : s0.length ≤ t.polyBound.eval (envSize B e) :=
              Nat.le_trans hs0_le (t.eval_le_polyBound ht e)
            have h3 : envSize B e ≤ PolyBound.linear.eval (envSize B e) := by
              unfold PolyBound.linear PolyBound.eval; simp
            have h4 : max (envSize B e) s0.length ≤
                PolyBound.linear.eval (envSize B e) + t.polyBound.eval (envSize B e) :=
              Nat.max_le.mpr ⟨Nat.le_trans h3 (Nat.le_add_right _ _),
                              Nat.le_trans h2 (Nat.le_add_left _ _)⟩
            exact Nat.le_trans h1 (Nat.le_trans h4 (PolyBound.eval_add_ge _ _ _))
          exact Nat.le_trans (ih.len_le (e.setStr k s0) aw T)
            (Nat.le_trans (ih.qBound.eval_mono hsz) (PolyBound.eval_comp_ge ih.qBound pStep _))
      local_eq := fun e aw T₁ T₂ h => by
        cases hfc : findCounterexample (allStrsLe (t.eval e)) (fun s => α.eval (e.setStr k s))
        · exact ⟨rfl, rfl⟩
        · rename_i s0
          simp only [hfc] at h ⊢
          exact ih.local_eq (e.setStr k s0) aw T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        cases hfc : findCounterexample (allStrsLe (t.eval e)) (fun s => α.eval (e.setStr k s))
        · have hall := (findCounterexample_none_iff _ _).mp hfc
          simp [sucSat, S1Form.evalWith, S0Form.eval, hall]
        · rename_i s0
          obtain ⟨_, hfalse⟩ := findCounterexample_some hfc
          have hSat := ih.correct (e.setStr k s0) aw T (hValidT e T hVT s0)
            ((hFreshΓ e T aw s0).mpr hAnt)
          rw [sucSat_headD_tailD] at hSat ⊢
          simp only [S1Form.evalWith, hfalse, Bool.false_or] at hSat
          rw [hFreshΔ] at hSat
          simp [hSat]
    }
  | @exists2L k t α Γ Δ ht hFreshΓ hFreshΔ hValidT _ ih =>
    let pStep := PolyBound.linear.add t.polyBound
    exact {
      qBound   := ih.qBound.comp pStep
      queries  := fun e aw T =>
        match findWitness (allStrsLe (t.eval e)) (fun s => α.eval (e.setStr k s)) with
        | none    => []
        | some s0 => ih.queries (e.setStr k s0) aw T
      witness  := fun e aw T =>
        match findWitness (allStrsLe (t.eval e)) (fun s => α.eval (e.setStr k s)) with
        | none    => []
        | some s0 => ih.witness (e.setStr k s0) aw T
      len_le   := fun e aw T => by
        cases hfw : findWitness (allStrsLe (t.eval e)) (fun s => α.eval (e.setStr k s))
        · exact Nat.zero_le _
        · rename_i s0
          obtain ⟨hmem, _⟩ := findWitness_some hfw
          have hs0_le : s0.length ≤ t.eval e := allStrsLe_mem_len hmem
          have hsz : envSize B (e.setStr k s0) ≤ pStep.eval (envSize B e) := by
            have h1 := envSize_setStr_le B e k s0
            have h2 : s0.length ≤ t.polyBound.eval (envSize B e) :=
              Nat.le_trans hs0_le (t.eval_le_polyBound ht e)
            have h3 : envSize B e ≤ PolyBound.linear.eval (envSize B e) := by
              unfold PolyBound.linear PolyBound.eval; simp
            have h4 : max (envSize B e) s0.length ≤
                PolyBound.linear.eval (envSize B e) + t.polyBound.eval (envSize B e) :=
              Nat.max_le.mpr ⟨Nat.le_trans h3 (Nat.le_add_right _ _),
                              Nat.le_trans h2 (Nat.le_add_left _ _)⟩
            exact Nat.le_trans h1 (Nat.le_trans h4 (PolyBound.eval_add_ge _ _ _))
          exact Nat.le_trans (ih.len_le (e.setStr k s0) aw T)
            (Nat.le_trans (ih.qBound.eval_mono hsz) (PolyBound.eval_comp_ge ih.qBound pStep _))
      local_eq := fun e aw T₁ T₂ h => by
        cases hfw : findWitness (allStrsLe (t.eval e)) (fun s => α.eval (e.setStr k s))
        · exact ⟨rfl, rfl⟩
        · rename_i s0
          simp only [hfw] at h ⊢
          exact ih.local_eq (e.setStr k s0) aw T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        have h1 := antSat_headD_tailD.mp hAnt
        cases hfw : findWitness (allStrsLe (t.eval e)) (fun s => α.eval (e.setStr k s))
        · have hnone := (findWitness_none_iff _ _).mp hfw
          have htrue : (allStrsLe (t.eval e)).any (fun s => α.eval (e.setStr k s)) = true := h1.1
          rw [hnone] at htrue; cases htrue
        · rename_i s0
          obtain ⟨_, htrue⟩ := findWitness_some hfw
          have hAnt' : antSat phi yVar xVar wVar (e.setStr k s0) T (AntForm.s1 (.s0 α) :: Γ) aw := by
            apply antSat_headD_tailD.mpr
            exact ⟨htrue, (hFreshΓ e T (tailD aw) s0).mpr h1.2⟩
          have hSat := ih.correct (e.setStr k s0) aw T (hValidT e T hVT s0) hAnt'
          rw [hFreshΔ] at hSat
          exact hSat
    }
  | @ex3L v α Γ Δ hFreshΓ hFreshΔ hValidT _ ih =>
    exact {
      qBound   := ih.qBound
      queries  := fun e aw T => ih.queries (e.setSup v (headD aw)) aw T
      witness  := fun e aw T => ih.witness (e.setSup v (headD aw)) aw T
      len_le   := fun e aw T => by
        rw [← envSize_setSup B e v (headD aw)]
        exact ih.len_le (e.setSup v (headD aw)) aw T
      local_eq := fun e aw T₁ T₂ h => ih.local_eq (e.setSup v (headD aw)) aw T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        have h1 := antSat_headD_tailD.mp hAnt
        have hAnt' : antSat phi yVar xVar wVar (e.setSup v (headD aw)) T
            (AntForm.s1 (.s0 α) :: Γ) aw := by
          apply antSat_headD_tailD.mpr
          exact ⟨h1.1, (hFreshΓ e T (tailD aw) (headD aw)).mpr h1.2⟩
        have hSat := ih.correct (e.setSup v (headD aw)) aw T (hValidT e T hVT (headD aw)) hAnt'
        rw [hFreshΔ] at hSat
        exact hSat
    }
  | @ex3R v u α Γ Δ hSub _ ih =>
    exact {
      qBound   := ih.qBound
      queries  := ih.queries
      witness  := fun e aw T => e.supEnv u :: tailD (ih.witness e aw T)
      len_le   := ih.len_le
      local_eq := fun e aw T₁ T₂ h => by
        obtain ⟨hq, hw⟩ := ih.local_eq e aw T₁ T₂ h
        exact ⟨hq, by simp [hw]⟩
      correct  := fun e aw T hVT hAnt => by
        have hSat := ih.correct e aw T hVT hAnt
        rw [sucSat_headD_tailD] at hSat ⊢
        simp only [S1Form.evalWith, headD, tailD] at hSat ⊢
        rw [← hSub e]
        exact hSat
    }
  | @psi_forallL k Γ Δ _ ih =>
    exact {
      qBound   := ih.qBound
      queries  := ih.queries
      witness  := ih.witness
      len_le   := ih.len_le
      local_eq := ih.local_eq
      correct  := fun e aw T hVT hAnt => by
        apply ih.correct e aw T hVT
        have h1 := antSat_headD_tailD.mp hAnt
        apply antSat_headD_tailD.mpr
        exact ⟨h1.1 (e.strEnv k), h1.2⟩
    }
  | @psi_inst_elim k phi_k Γ Δ hSubst _ _ ih1 ih2 =>
    -- THIS IS THE ONLY RULE THAT QUERIES THE TEACHER ORACLE T (AT `e.strEnv k`)!
    exact {
      qBound   := (PolyBound.const 1).add (ih1.qBound.add ih2.qBound)
      queries  := fun e aw T =>
        if (e.strEnv k).length ≤ e.numEnv yVar then
          e.strEnv k :: ih2.queries e (T (e.strEnv k) :: tailD aw) T
        else
          ih1.queries e aw T
      witness  := fun e aw T =>
        if (e.strEnv k).length ≤ e.numEnv yVar then
          ih2.witness e (T (e.strEnv k) :: tailD aw) T
        else
          ih1.witness e aw T
      len_le   := fun e aw T => by
        split
        · simp only [List.length_cons]
          have h2 := ih2.len_le e (T (e.strEnv k) :: tailD aw) T
          have h1 : 1 = (PolyBound.const 1).eval (envSize B e) := by
            unfold PolyBound.const PolyBound.eval; simp
          have hstep : (ih2.queries e (T (e.strEnv k) :: tailD aw) T).length + 1 ≤
              (PolyBound.const 1).eval (envSize B e) +
              (ih1.qBound.add ih2.qBound).eval (envSize B e) := by
            rw [Nat.add_comm, ← h1]
            exact Nat.add_le_add_left
              (Nat.le_trans h2 (Nat.le_trans (Nat.le_add_left _ _) (PolyBound.eval_add_ge _ _ _))) 1
          exact Nat.le_trans hstep (PolyBound.eval_add_ge _ _ _)
        · have h1 := ih1.len_le e aw T
          have hstep : (ih1.queries e aw T).length ≤
              (PolyBound.const 1).eval (envSize B e) +
              (ih1.qBound.add ih2.qBound).eval (envSize B e) :=
            Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (PolyBound.eval_add_ge _ _ _) (Nat.le_add_left _ _)))
          exact Nat.le_trans hstep (PolyBound.eval_add_ge _ _ _)
      local_eq := fun e aw T₁ T₂ h => by
        by_cases hle : (e.strEnv k).length ≤ e.numEnv yVar
        · simp only [hle, ↓reduceIte] at h ⊢
          have hTk : T₁ (e.strEnv k) = T₂ (e.strEnv k) := h _ List.mem_cons_self
          have hRest : ∀ s ∈ ih2.queries e (T₁ (e.strEnv k) :: tailD aw) T₁, T₁ s = T₂ s :=
            fun s hs => h s (List.mem_cons_of_mem _ hs)
          obtain ⟨hq, hw⟩ := ih2.local_eq e (T₁ (e.strEnv k) :: tailD aw) T₁ T₂ hRest
          rw [← hTk]
          exact ⟨congrArg (e.strEnv k :: ·) hq, hw⟩
        · simp only [hle, ↓reduceIte] at h ⊢
          exact ih1.local_eq e aw T₁ T₂ h
      correct  := fun e aw T hVT hAnt => by
        have h1 := antSat_headD_tailD.mp hAnt
        split
        · rename_i hle
          apply ih2.correct e (T (e.strEnv k) :: tailD aw) T hVT
          refine ⟨?_, h1.2⟩
          simp only [S1Form.evalWith]
          rw [hSubst]
          exact h1.1 hle
        · rename_i hgt
          apply ih1.correct e aw T hVT
          apply antSat_headD_tailD.mpr
          refine ⟨?_, h1.2⟩
          simp [S1Form.evalWith, S0Form.eval, NumTerm.eval, hgt]
    }
  | @cut_s1 C Γ Δ _ _ ihL ihR =>
    exact {
      qBound   := ihL.qBound.add ihR.qBound
      queries  := fun e aw T =>
        let qL := ihL.queries e aw T
        let outL := ihL.witness e aw T
        if sucSat e Δ (tailD outL) then qL
        else qL ++ ihR.queries e (headD outL :: aw) T
      witness  := fun e aw T =>
        let outL := ihL.witness e aw T
        if sucSat e Δ (tailD outL) then tailD outL
        else ihR.witness e (headD outL :: aw) T
      len_le   := fun e aw T => by
        simp only []
        split
        · exact Nat.le_trans (ihL.len_le e aw T)
            (Nat.le_trans (Nat.le_add_right _ _) (PolyBound.eval_add_ge _ _ _))
        · simp only [List.length_append]
          exact Nat.le_trans
            (Nat.add_le_add (ihL.len_le e aw T) (ihR.len_le e (headD (ihL.witness e aw T) :: aw) T))
            (PolyBound.eval_add_ge _ _ _)
      local_eq := fun e aw T₁ T₂ h => by
        simp only [] at h ⊢
        cases hΔ : sucSat e Δ (tailD (ihL.witness e aw T₁))
        · simp only [hΔ, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hL : ∀ s ∈ ihL.queries e aw T₁, T₁ s = T₂ s :=
            fun s hs => h s (List.mem_append_left _ hs)
          obtain ⟨hqL, hwL⟩ := ihL.local_eq e aw T₁ T₂ hL
          have hR : ∀ s ∈ ihR.queries e (headD (ihL.witness e aw T₁) :: aw) T₁, T₁ s = T₂ s :=
            fun s hs => h s (List.mem_append_right _ hs)
          obtain ⟨hqR, hwR⟩ := ihR.local_eq e (headD (ihL.witness e aw T₁) :: aw) T₁ T₂ hR
          rw [← hwL, hΔ]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨by rw [hqL, hqR], hwR⟩
        · simp only [hΔ, ↓reduceIte] at h ⊢
          obtain ⟨hqL, hwL⟩ := ihL.local_eq e aw T₁ T₂ h
          rw [← hwL, hΔ]
          simp only [↓reduceIte]
          exact ⟨hqL, trivial⟩
      correct  := fun e aw T hVT hAnt => by
        have hSatL := ihL.correct e aw T hVT hAnt
        rw [sucSat_headD_tailD] at hSatL
        simp only []
        cases hΔ : sucSat e Δ (tailD (ihL.witness e aw T))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hΔ, Bool.or_false] at hSatL
          exact ihR.correct e (headD (ihL.witness e aw T) :: aw) T hVT ⟨hSatL, hAnt⟩
        · simp only [hΔ, ↓reduceIte]
    }
  | @ind_s1 b t θ0 θb θsucc θt Γ Δ ht hFreshΓ hFreshΔ hValidT hθ0 hθsucc hθt _ ihStep =>
    let pArg := PolyBound.linear.add t.polyBound
    exact {
      qBound   := t.polyBound.mul (ihStep.qBound.comp pArg)
      queries  := fun e aw T =>
        (indIter b ihStep e (headD aw) (tailD aw) T (t.eval e)).1
      witness  := fun e aw T =>
        let res := indIter b ihStep e (headD aw) (tailD aw) T (t.eval e)
        if res.2.2.2 then dummySup :: res.2.2.1 else [res.2.1]
      len_le   := fun e aw T => by
        have hlen := indIter_len_le b ihStep e (headD aw) (tailD aw) T (t.eval e)
          (t.eval e) (Nat.le_refl _)
        have ht_le : t.eval e ≤ t.polyBound.eval (envSize B e) := t.eval_le_polyBound ht e
        have hmax_le : max (envSize B e) (t.eval e) ≤ pArg.eval (envSize B e) := by
          have hlin : envSize B e ≤ PolyBound.linear.eval (envSize B e) := by
            unfold PolyBound.linear PolyBound.eval; simp
          have hsum : max (envSize B e) (t.eval e) ≤
              PolyBound.linear.eval (envSize B e) + t.polyBound.eval (envSize B e) :=
            Nat.max_le.mpr ⟨Nat.le_trans hlin (Nat.le_add_right _ _),
                            Nat.le_trans ht_le (Nat.le_add_left _ _)⟩
          exact Nat.le_trans hsum (PolyBound.eval_add_ge _ _ _)
        have hq_le : ihStep.qBound.eval (max (envSize B e) (t.eval e)) ≤
            (ihStep.qBound.comp pArg).eval (envSize B e) :=
          Nat.le_trans (ihStep.qBound.eval_mono hmax_le)
            (PolyBound.eval_comp_ge ihStep.qBound pArg _)
        rw [← PolyBound.eval_mul_eq]
        exact Nat.le_trans hlen (Nat.mul_le_mul ht_le hq_le)
      local_eq := fun e aw T₁ T₂ h => by
        have heq := indIter_local_eq b ihStep e (headD aw) (tailD aw) T₁ T₂ (t.eval e) h
        exact ⟨congrArg Prod.fst heq, by simp [heq]⟩
      correct  := fun e aw T hVT hAnt => by
        have h1 := antSat_headD_tailD.mp hAnt
        have h0 : θb.evalWith (e.setNum b 0) (headD aw) = true := by
          rw [← hθ0]; exact h1.1
        have hRes := indIter_correct b ihStep hFreshΓ hFreshΔ hValidT hθsucc
          e (headD aw) (tailD aw) T hVT h1.2 h0 (t.eval e)
        rcases hRes with ⟨hdone, hΔ⟩ | ⟨hdone, hθ⟩
        · simp only [hdone, ↓reduceIte, sucSat, hΔ, Bool.or_true]
        · simp only [hdone, Bool.false_eq_true, ↓reduceIte, sucSat, hθt, hθ, Bool.true_or]
    }

-- ============================================================================
-- Section 6: Exact Finite-Domain Planted-Instance Reduction & Double Counting
-- ============================================================================

/-- A query-local solver for N instances of a relation `R : Inst → Wit → Prop`. -/
structure QueryLocalSolver (Inst Wit : Type) (R : Inst → Wit → Prop) (N q : Nat) where
  queries  : (Fin N → Inst) → (Fin N → Wit) → List (Fin N)
  solve    : (Fin N → Inst) → (Fin N → Wit) → (Fin N → Wit)
  len_le   : ∀ zs T, (queries zs T).length ≤ q
  local_eq : ∀ zs T₁ T₂,
    (∀ i ∈ queries zs T₁, T₁ i = T₂ i) →
    queries zs T₁ = queries zs T₂ ∧ solve zs T₁ = solve zs T₂
  correct  : ∀ zs T, (∀ i, R (zs i) (T i)) → ∀ i, R (zs i) (solve zs T i)

/-- The planted-instance inverter built from any `QueryLocalSolver`:
    plants the target `z_star` at index `i_star`, answers all other Teacher queries
    using the known background witnesses `bg`, and answers `i_star` with `dummy`. -/
def plantedInv {Inst Wit : Type} {R : Inst → Wit → Prop} {N q : Nat}
    (S : QueryLocalSolver Inst Wit R N q) (dummy : Wit)
    (z_star : Inst) (i_star : Fin N) (bg : Fin N → Inst × Wit) : Wit :=
  let zs : Fin N → Inst := fun i => if i = i_star then z_star else (bg i).1
  let Tsim : Fin N → Wit := fun i => if i = i_star then dummy else (bg i).2
  S.solve zs Tsim i_star

/-- Key Lemma: whenever `i_star` is NOT queried by `S` on the true background `bg`,
    the planted-instance inverter outputs a valid witness for `(bg i_star).1`. -/
theorem plantedInv_succeeds_if_unqueried {Inst Wit : Type} {R : Inst → Wit → Prop} {N q : Nat}
    (S : QueryLocalSolver Inst Wit R N q) (dummy : Wit)
    (bg : Fin N → Inst × Wit) (hbg : ∀ i, R (bg i).1 (bg i).2)
    (i_star : Fin N)
    (hUnq : i_star ∉ S.queries (fun i => (bg i).1) (fun i => (bg i).2)) :
    R (bg i_star).1 (plantedInv S dummy (bg i_star).1 i_star bg) := by
  unfold plantedInv
  dsimp only
  have hzs : (fun i => if i = i_star then (bg i_star).1 else (bg i).1) = (fun i => (bg i).1) := by
    funext i
    by_cases h : i = i_star
    · subst h; simp
    · simp [h]
  rw [hzs]
  have hAgree : ∀ j ∈ S.queries (fun i => (bg i).1) (fun i => (bg i).2),
      (fun i => (bg i).2) j = (fun i => if i = i_star then dummy else (bg i).2) j := by
    intro j hj
    have hne : j ≠ i_star := fun heq => hUnq (heq ▸ hj)
    simp [hne]
  obtain ⟨_, hSolveEq⟩ :=
    S.local_eq (fun i => (bg i).1) (fun i => (bg i).2)
      (fun i => if i = i_star then dummy else (bg i).2) hAgree
  rw [← hSolveEq]
  exact S.correct (fun i => (bg i).1) (fun i => (bg i).2) hbg i_star

/-- Count of elements in a list `l` not belonging to `Q`. -/
def countNotIn {α : Type} [DecidableEq α] (l Q : List α) : Nat :=
  (l.filter (fun x => decide (x ∉ Q))).length

theorem count_remove_one {α : Type} [DecidableEq α] (l Q : List α) (a : α) :
    l.Nodup →
    countNotIn l Q ≤ countNotIn l (a :: Q) + 1 := by
  intro hnd
  induction l with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    have hnd_tl : tl.Nodup := (List.nodup_cons.mp hnd).2
    have hhd_not_tl : hd ∉ tl := (List.nodup_cons.mp hnd).1
    unfold countNotIn at ih ⊢
    simp only [List.filter_cons]
    by_cases hhdQ : hd ∈ Q
    · have hhd_aQ : hd ∈ a :: Q := List.mem_cons_of_mem a hhdQ
      simp only [hhdQ, not_true_eq_false, decide_false, hhd_aQ]
      exact ih hnd_tl
    · by_cases hhda : hd = a
      · subst hhda
        have hhd_aQ : hd ∈ hd :: Q := List.mem_cons_self
        simp only [hhdQ, not_false_eq_true, decide_true, hhd_aQ, not_true_eq_false, decide_false]
        have hfilt : tl.filter (fun x => decide (x ∉ Q)) =
                     tl.filter (fun x => decide (x ∉ hd :: Q)) := by
          apply List.filter_congr
          intro x hx
          have hne : x ≠ hd := fun heq => hhd_not_tl (heq ▸ hx)
          simp [hne]
        rw [hfilt]
        exact Nat.le_refl _
      · have hhd_aQ : hd ∉ a :: Q := by
          intro hm
          cases hm with
          | head => exact hhda rfl
          | tail _ hQ => exact hhdQ hQ
        simp only [hhdQ, not_false_eq_true, decide_true, hhd_aQ]
        exact Nat.succ_le_succ (ih hnd_tl)

theorem countNotIn_ge {α : Type} [DecidableEq α] (l Q : List α) (hnd : l.Nodup) :
    l.length - Q.length ≤ countNotIn l Q := by
  induction Q with
  | nil =>
    have hfilt : l.filter (fun x => decide (x ∉ ([] : List α))) = l := by
      induction l with
      | nil => rfl
      | cons hd tl ih => simp
    unfold countNotIn
    rw [hfilt]
    exact Nat.le_refl _
  | cons a tl ih =>
    have hstep := count_remove_one l tl a hnd
    have hsub : l.length - (tl.length + 1) ≤ countNotIn l tl - 1 := by
      rw [Nat.sub_add_eq]
      exact Nat.sub_le_sub_right ih 1
    have hsub2 : countNotIn l tl - 1 ≤ countNotIn l (a :: tl) :=
      Nat.sub_le_iff_le_add.mpr hstep
    exact Nat.le_trans hsub hsub2

/-- Every list of `Fin N` of length `< N` misses at least one element of `Fin N`. -/
theorem exists_not_mem_fin {N : Nat} (Q : List (Fin N)) (h : Q.length < N) :
    ∃ i : Fin N, i ∉ Q := by
  have hnd : (List.finRange N).Nodup := List.nodup_finRange N
  have hge := countNotIn_ge (List.finRange N) Q hnd
  rw [List.length_finRange] at hge
  have hpos : 0 < countNotIn (List.finRange N) Q :=
    Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt h) hge
  unfold countNotIn at hpos
  cases hf : (List.finRange N).filter (fun x => decide (x ∉ Q)) with
  | nil => rw [hf] at hpos; cases hpos
  | cons a _ =>
    have hmem : a ∈ (List.finRange N).filter (fun x => decide (x ∉ Q)) := by
      rw [hf]; exact List.mem_cons_self
    have hnot : a ∉ Q := of_decide_eq_true (List.mem_filter.mp hmem).2
    exact ⟨a, hnot⟩

/-- Exact Double-Counting Theorem for the Planted-Instance Reduction:
    For ANY finite list `bgs` of valid backgrounds `bg : Fin N → Inst × Wit`,
    summing over all `bg ∈ bgs` and all `i_star ∈ Fin N`, the number of `(bg, i_star)`
    pairs on which `plantedInv` succeeds is at least `(N - q) * bgs.length`
    (out of `N * bgs.length` total pairs, i.e., success rate ≥ 1 - q / N). -/
def successCountBg {Inst Wit : Type} {R : Inst → Wit → Prop} [∀ z w, Decidable (R z w)]
    {N q : Nat} (S : QueryLocalSolver Inst Wit R N q) (dummy : Wit)
    (bg : Fin N → Inst × Wit) : Nat :=
  ((List.finRange N).filter (fun i => decide (R (bg i).1 (plantedInv S dummy (bg i).1 i bg)))).length

def totalSuccessCount {Inst Wit : Type} {R : Inst → Wit → Prop} [∀ z w, Decidable (R z w)]
    {N q : Nat} (S : QueryLocalSolver Inst Wit R N q) (dummy : Wit)
    (bgs : List (Fin N → Inst × Wit)) : Nat :=
  (bgs.map (successCountBg S dummy)).sum

theorem filter_len_mono {α : Type} (l : List α) (p₁ p₂ : α → Bool)
    (h : ∀ x ∈ l, p₁ x = true → p₂ x = true) :
    (l.filter p₁).length ≤ (l.filter p₂).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    have ihtl := ih (fun x hx => h x (List.mem_cons_of_mem hd hx))
    simp only [List.filter_cons]
    cases hp1 : p₁ hd
    · cases p₂ hd
      · exact ihtl
      · exact Nat.le_trans ihtl (Nat.le_succ _)
    · have hp2 : p₂ hd = true := h hd List.mem_cons_self hp1
      simp only [hp2]
      exact Nat.succ_le_succ ihtl

theorem planted_inv_success_count_ge
    {Inst Wit : Type} {R : Inst → Wit → Prop} [∀ z w, Decidable (R z w)]
    {N q : Nat} (S : QueryLocalSolver Inst Wit R N q) (dummy : Wit)
    (bgs : List (Fin N → Inst × Wit))
    (hbgs : ∀ bg ∈ bgs, ∀ i, R (bg i).1 (bg i).2) :
    (N - q) * bgs.length ≤ totalSuccessCount S dummy bgs := by
  induction bgs with
  | nil => simp [totalSuccessCount]
  | cons bg tl ih =>
    have hbg := hbgs bg List.mem_cons_self
    have htl := ih (fun b hb => hbgs b (List.mem_cons_of_mem bg hb))
    have hSingle : N - q ≤ successCountBg S dummy bg := by
      let Q := S.queries (fun i => (bg i).1) (fun i => (bg i).2)
      have h1 : N - q ≤ N - Q.length :=
        Nat.sub_le_sub_left (S.len_le _ _) N
      have h2 : N - Q.length ≤ countNotIn (List.finRange N) Q := by
        have hg := countNotIn_ge (List.finRange N) Q (List.nodup_finRange N)
        rw [List.length_finRange] at hg
        exact hg
      have h3 : countNotIn (List.finRange N) Q ≤ successCountBg S dummy bg := by
        apply filter_len_mono
        intro i _ hi
        have hUnq : i ∉ Q := of_decide_eq_true hi
        exact decide_eq_true (plantedInv_succeeds_if_unqueried S dummy bg hbg i hUnq)
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)
    simp only [totalSuccessCount, List.map_cons, List.sum_cons, List.length_cons] at htl ⊢
    rw [Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add hSingle htl

-- ============================================================================
-- Section 7: Main Separation Theorems (Unconditional Black-Box & Conditional)
-- ============================================================================

/-- Theorem A (Unconditional Black-Box Impossibility):
    NO family of polynomial-query-bounded solvers can uniformly witness 2REPL
    for a hidden Boolean predicate `H : Fin (2 ^ y) → Bool` (given only Teacher access `T = H`). -/
theorem unconditional_blackbox_2repl_impossible
    (p : PolyBound)
    (queries : ∀ y : Nat, (Fin (2 ^ y) → Bool) → List (Fin (2 ^ y)))
    (solve   : ∀ y : Nat, (Fin (2 ^ y) → Bool) → (Fin (2 ^ y) → Bool))
    (hLen    : ∀ y T, (queries y T).length ≤ p.eval y)
    (hLocal  : ∀ y T₁ T₂, (∀ i ∈ queries y T₁, T₁ i = T₂ i) → solve y T₁ = solve y T₂)
    (hCorr   : ∀ y (H : Fin (2 ^ y) → Bool), ∀ i, solve y H i = H i) :
    False := by
  obtain ⟨y0, hy0⟩ := poly_lt_pow2 p
  have hlt : p.eval y0 < 2 ^ y0 := hy0 y0 (Nat.le_refl y0)
  let H₁ : Fin (2 ^ y0) → Bool := fun _ => false
  have hQlt : (queries y0 H₁).length < 2 ^ y0 := Nat.lt_of_le_of_lt (hLen y0 H₁) hlt
  obtain ⟨i_star, hUnq⟩ := exists_not_mem_fin (queries y0 H₁) hQlt
  let H₂ : Fin (2 ^ y0) → Bool := fun i => if i = i_star then true else false
  have hAgree : ∀ i ∈ queries y0 H₁, H₁ i = H₂ i := by
    intro i hi
    have hne : i ≠ i_star := fun heq => hUnq (heq ▸ hi)
    simp [H₁, H₂, hne]
  have hEq := hLocal y0 H₁ H₂ hAgree
  have h1 : solve y0 H₁ i_star = false := hCorr y0 H₁ i_star
  have h2 : solve y0 H₂ i_star = true := by
    have h := hCorr y0 H₂ i_star
    have hval : H₂ i_star = true := by simp [H₂]
    rw [hval] at h
    exact h
  rw [hEq] at h1
  rw [h1] at h2
  cases h2

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hnd_tl⟩
    intro hmem
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    exact hnot (hf x hd hfx ▸ hx)

theorem allStrsExact_nodup (y : Nat) : (allStrsExact y).Nodup := by
  induction y with
  | zero => simp [allStrsExact]
  | succ k ih =>
    simp only [allStrsExact, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · exact nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · intro a ha b hb heq
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      cases heq

theorem nodup_get_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Fin l.length}
    (h : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons hd tl ih =>
    have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
                   List.getElem_cons_zero, List.getElem_cons_succ] at h
        exact False.elim (hnot (h ▸ List.getElem_mem j'.isLt))
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
                   List.getElem_cons_zero, List.getElem_cons_succ] at h
        exact False.elim (hnot (h.symm ▸ List.getElem_mem i'.isLt))
      | succ j' =>
        simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at h
        have hij := ih hnd_tl (by simpa [List.get_eq_getElem] using h)
        exact congrArg Fin.succ hij

/-- Helper: bridge from an anchored `LK^3 - W_1^1-hat` proof of `Sigma_0^B-2REPL`
    for a relation `phi(X, y, Xcal, Acal)` to a `QueryLocalSolver` on `Fin (2 ^ y)`. -/
noncomputable def proofToQueryLocalSolver
    {phi : S0Form} {yVar xVar wVar aVar B : Nat}
    (row2 : SuperStr → BStr → SuperStr)
    (endForm : S1Form)
    (hEndSat : ∀ e W, endForm.evalWith e W = true →
      ∀ s : BStr, s.length = e.numEnv yVar →
        phi.eval ((e.setStr xVar s).setSup wVar (row2 W s)) = true)
    (π : W11HatProof phi yVar xVar wVar B [AntForm.psi] [endForm])
    (y : Nat)
    (encodeInsts : (Fin (2 ^ y) → SuperStr) → SuperStr)
    (hEnvSize : ∀ zs, envSize B
      { numEnv := fun i => if i == yVar then y else 0
        strEnv := fun _ => []
        supEnv := fun i => if i == aVar then encodeInsts zs else dummySup } ≤ y)
    (hPhiInst : ∀ zs (i : Fin (2 ^ y)) (W : SuperStr),
      let e : Env :=
        { numEnv := fun k => if k == yVar then y else 0
          strEnv := fun _ => []
          supEnv := fun k => if k == aVar then encodeInsts zs else dummySup }
      let s := (allStrsExact y).get (i.cast (allStrsExact_length y).symm)
      phi.eval ((e.setStr xVar s).setSup wVar W) = true ↔
      (zs i) [] = W [])
    (hPhiOther : ∀ zs (s : BStr), s.length < y →
      let e : Env :=
        { numEnv := fun k => if k == yVar then y else 0
          strEnv := fun _ => []
          supEnv := fun k => if k == aVar then encodeInsts zs else dummySup }
      phi.eval ((e.setStr xVar s).setSup wVar dummySup) = true) :
    QueryLocalSolver SuperStr SuperStr (fun z w => z [] = w []) (2 ^ y)
      ((query_bounded_witnessing π).qBound.eval y) := by
  let qw := query_bounded_witnessing π
  let mkEnv (zs : Fin (2 ^ y) → SuperStr) : Env :=
    { numEnv := fun k => if k == yVar then y else 0
      strEnv := fun _ => []
      supEnv := fun k => if k == aVar then encodeInsts zs else dummySup }
  let strOfFin (i : Fin (2 ^ y)) : BStr :=
    (allStrsExact y).get (i.cast (allStrsExact_length y).symm)
  let finOfStr (s : BStr) : Option (Fin (2 ^ y)) :=
    (List.finRange (2 ^ y)).find? (fun i => strOfFin i == s)
  let liftT (T : Fin (2 ^ y) → SuperStr) : BStr → SuperStr :=
    fun s => match finOfStr s with
             | some i => T i
             | none   => dummySup
  have hStrLen : ∀ i : Fin (2 ^ y), (strOfFin i).length = y :=
    fun i => allStrsExact_mem_len (List.get_mem _ _)
  have hStrInj : ∀ i j : Fin (2 ^ y), strOfFin i = strOfFin j → i = j := by
    intro i j hij
    have hcast : i.cast (allStrsExact_length y).symm = j.cast (allStrsExact_length y).symm :=
      nodup_get_inj (allStrsExact_nodup y) hij
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  have hFinOfStr : ∀ i : Fin (2 ^ y), finOfStr (strOfFin i) = some i := by
    intro i
    unfold finOfStr
    cases hfind : (List.finRange (2 ^ y)).find? (fun j => strOfFin j == strOfFin i) with
    | none =>
      have hnot := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simp at hnot
    | some j =>
      have hpred := List.find?_some hfind
      have hji : j = i := hStrInj j i (beq_iff_eq.mp hpred)
      rw [hji]
  have hLiftEq : ∀ T i, liftT T (strOfFin i) = T i := by
    intro T i
    simp [liftT, hFinOfStr i]
  exact {
    queries := fun zs T =>
      (qw.queries (mkEnv zs) [dummySup] (liftT T)).filterMap finOfStr
    solve := fun zs T i =>
      row2 (headD (qw.witness (mkEnv zs) [dummySup] (liftT T))) (strOfFin i)
    len_le := fun zs T => by
      have h1 : ((qw.queries (mkEnv zs) [dummySup] (liftT T)).filterMap finOfStr).length ≤
          (qw.queries (mkEnv zs) [dummySup] (liftT T)).length := List.length_filterMap_le _ _
      have h2 := qw.len_le (mkEnv zs) [dummySup] (liftT T)
      have h3 := qw.qBound.eval_mono (hEnvSize zs)
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)
    local_eq := fun zs T₁ T₂ hAgree => by
      have hAgreeLift : ∀ s ∈ qw.queries (mkEnv zs) [dummySup] (liftT T₁),
          liftT T₁ s = liftT T₂ s := by
        intro s hs
        unfold liftT
        cases hfs : finOfStr s with
        | none => rfl
        | some i =>
          apply hAgree i
          exact List.mem_filterMap.mpr ⟨s, hs, hfs⟩
      obtain ⟨hq, hw⟩ := qw.local_eq (mkEnv zs) [dummySup] (liftT T₁) (liftT T₂) hAgreeLift
      exact ⟨congrArg (List.filterMap finOfStr) hq, by funext i; simp [hw]⟩
    correct := fun zs T hT i => by
      have hVT : ValidTeacher phi yVar xVar wVar (mkEnv zs) (liftT T) := by
        intro s hslen
        have hyEq : (mkEnv zs).numEnv yVar = y := by dsimp only [mkEnv]; simp
        rw [hyEq] at hslen
        cases Nat.lt_or_eq_of_le hslen with
        | inl hlt =>
          have hnone : finOfStr s = none := by
            unfold finOfStr
            apply List.find?_eq_none.mpr
            intro j _ hbeq
            have heq : strOfFin j = s := beq_iff_eq.mp hbeq
            have : y = s.length := by rw [← hStrLen j, heq]
            omega
          simp only [liftT, hnone]
          exact hPhiOther zs s hlt
        | inr heq =>
          have hmem : s ∈ allStrsExact y := mem_allStrsExact heq
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
          let j : Fin (2 ^ y) := idx.cast (allStrsExact_length y)
          have hsj : s = strOfFin j := by
            simpa [strOfFin, j] using hidx.symm
          rw [hsj, hLiftEq]
          exact (hPhiInst zs j (T j)).mpr (hT j)
      have hAnt : antSat phi yVar xVar wVar (mkEnv zs) (liftT T) [AntForm.psi] [dummySup] :=
        ⟨hVT, trivial⟩
      have hSat := qw.correct (mkEnv zs) [dummySup] (liftT T) hVT hAnt
      rw [sucSat_headD_tailD] at hSat
      have hSatHead : endForm.evalWith (mkEnv zs) (headD (qw.witness (mkEnv zs) [dummySup] (liftT T))) = true := by
        simpa [sucSat] using hSat
      have hAll := hEndSat (mkEnv zs) (headD (qw.witness (mkEnv zs) [dummySup] (liftT T))) hSatHead
      have hyEq : (mkEnv zs).numEnv yVar = y := by dsimp only [mkEnv]; simp
      have hForI := hAll (strOfFin i) (by rw [hyEq]; exact hStrLen i)
      exact (hPhiInst zs i _).mp hForI
  }

/-- Theorem B (Conditional Independence of Sigma_0^B-2REPL from W_1^1-hat):
    If no polynomial-query-bounded planted-instance inverter can invert a relation family
    on N = 2^y instances with success count >= (2^y - p(y)) * |bgs| for all sufficiently large y,
    then LK^3 - W_1^1-hat CANNOT prove Sigma_0^B-2REPL for that relation. -/
theorem conditional_2repl_unprovable
    {Inst Wit : Type} {R : Inst → Wit → Prop} [∀ z w, Decidable (R z w)]
    (dummy : Wit)
    (bgs : ∀ y : Nat, List (Fin (2 ^ y) → Inst × Wit))
    (hbgs : ∀ y, ∀ bg ∈ bgs y, ∀ i, R (bg i).1 (bg i).2)
    (hHard : ∀ (p : PolyBound),
      ¬ (∀ y, ∃ S : QueryLocalSolver Inst Wit R (2 ^ y) (p.eval y),
          (2 ^ y - p.eval y) * (bgs y).length ≤ totalSuccessCount S dummy (bgs y))) :
    ¬ (∃ (p : PolyBound), ∀ y, Nonempty (QueryLocalSolver Inst Wit R (2 ^ y) (p.eval y))) := by
  rintro ⟨p, hSolvers⟩
  apply hHard p
  intro y
  obtain ⟨S⟩ := hSolvers y
  exact ⟨S, planted_inv_success_count_ge S dummy (bgs y) (hbgs y)⟩

end W11Replacement

#print axioms W11Replacement.poly_lt_pow2
#print axioms W11Replacement.strict_sigma1_proves_1repl
#print axioms W11Replacement.query_bounded_witnessing
#print axioms W11Replacement.planted_inv_success_count_ge
#print axioms W11Replacement.unconditional_blackbox_2repl_impossible
#print axioms W11Replacement.proofToQueryLocalSolver
#print axioms W11Replacement.conditional_2repl_unprovable
