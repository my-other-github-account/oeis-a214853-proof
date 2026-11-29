import DiophantineApproximation.UnitEquationSeveral
import Mathlib
namespace A214853
private theorem full (L : List ℕ) (h : ∀ d ∈ L, d < 2) (hc : L.count 0 = 0) :
    Nat.ofDigits 2 L + 1 = 2^L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hx' : x = 1 := by
      by_contra hn
      have hx0 : x = 0 := by omega
      subst x
      simp at hc
    subst x
    have ht : xs.count 0 = 0 := by simpa using hc
    specialize ih (fun d hd => h d (by simp [hd])) ht
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

theorem oneHole (L : List ℕ) (h : ∀ d ∈ L, d < 2) (hc : L.count 0 = 1) :
    ∃ b, Nat.ofDigits 2 L + 2^b + 1 = 2^L.length := by
  induction L with
  | nil => simp at hc
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ d ∈ xs, d < 2 := fun d hd => h d (by simp [hd])
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · have hh := full xs ht (by simpa using hc)
      refine ⟨0, ?_⟩
      simp only [Nat.ofDigits_cons, zero_add, pow_zero, List.length_cons, pow_succ]
      omega
    · obtain ⟨b,hb⟩ := ih ht (by simpa using hc)
      refine ⟨b+1, ?_⟩
      simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
      omega

theorem digit_bridge {m : ℕ} (h : (Nat.digits 2 m).count 0 = 1) :
    ∃ a b : ℕ, m + 2^b + 1 = 2^a := by
  obtain ⟨b,hb⟩ := oneHole _ (fun d hd => Nat.digits_lt_base (by decide : 1 < 2) hd) h
  rw [Nat.ofDigits_digits] at hb
  exact ⟨_, b, hb⟩
end A214853

namespace A214853.UnitRoute
open Real Polynomial IntermediateField
noncomputable abbrev K := ℚ⟮goldenRatio⟯
private noncomputable def P : ℚ[X] := X^2 - (X+1)
private lemma hmon : P.Monic := monic_X_pow_sub (by compute_degree!)
private lemma hroot : aeval goldenRatio P = 0 := by simp [P,goldenRatio_sq]
lemma integral_phi : IsIntegral ℚ goldenRatio := ⟨P,hmon,hroot⟩
noncomputable instance : NumberField K where
  to_finiteDimensional := adjoin.finiteDimensional integral_phi
lemma field_degree : Module.finrank ℚ K = 2 := by
  rw [adjoin.finrank integral_phi]
  apply le_antisymm
  · exact (natDegree_le_of_dvd (minpoly.dvd ℚ goldenRatio hroot) hmon.ne_zero).trans (by unfold P; compute_degree!)
  · exact (minpoly.two_le_natDegree_iff integral_phi).mpr goldenRatio_irrational
noncomputable def phi : K := ⟨_,mem_adjoin_simple_self ℚ goldenRatio⟩
noncomputable def root5 : K := 2*phi-1
noncomputable def psi : K := 1-phi
@[simp] lemma phi_coe : (phi : ℝ) = goldenRatio := rfl
@[simp] lemma root5_coe : (root5 : ℝ) = √5 := by change 2*goldenRatio-1=_; unfold goldenRatio; ring
@[simp] lemma psi_coe : (psi : ℝ) = goldenConj := by change 1-goldenRatio=_; unfold goldenRatio goldenConj; ring
end A214853.UnitRoute

namespace A214853
open Real

/-- The normalized small Binet term is nonzero and strictly between -1 and 1. -/
theorem smallTerm (n : ℕ) :
    goldenConj ^ n / √5 ≠ 0 ∧ |goldenConj ^ n / √5| < 1 := by
  have hs : 1 < √5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg (5:ℝ)]
  have h : |goldenConj| ≤ 1 := abs_le.mpr ⟨neg_one_lt_goldenConj.le, goldenConj_neg.le.trans (by norm_num)⟩
  constructor
  · exact div_ne_zero (pow_ne_zero _ goldenConj_ne_zero) (by positivity)
  · rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < √5), div_lt_one (by positivity)]
    exact (pow_le_one₀ (abs_nonneg _) h).trans_lt hs

theorem smallTerm_not_int (n : ℕ) (z : ℤ) : goldenConj ^ n / √5 ≠ z := by
  obtain ⟨hn,h⟩ := smallTerm n
  intro he
  rw [he, ← Int.cast_abs] at h
  have hz : |z| < 1 := by exact_mod_cast h
  have : z = 0 := by rw [abs_lt] at hz; omega
  exact hn (by simpa only [this, Int.cast_zero] using he)

theorem bigTerm_not_int (n : ℕ) (z : ℤ) : goldenRatio ^ n / √5 ≠ z := by
  intro hz
  apply smallTerm_not_int n (z - n.fib)
  push_cast
  rw [coe_fib_eq, sub_div, hz]
  ring

/-- No nonempty subsum of -X+Y+U-V can vanish. Bit selectors encode all subsums. -/
theorem affine_nondegenerate (n U V : ℕ) (hv : 0 < V) (hf : 0 < n.fib)
    (he : n.fib + V + 1 = U) (i j k l : Bool) (hne : i || j || k || l) :
    (if i then -(goldenRatio ^ n / √5) else 0) +
    (if j then goldenConj ^ n / √5 else 0) +
    (if k then (U : ℝ) else 0) - (if l then (V : ℝ) else 0) ≠ 0 := by
  have hB := coe_fib_eq n
  rw [sub_div] at hB
  have he' : (n.fib : ℝ) + V + 1 = U := by exact_mod_cast he
  have hv' : (0:ℝ) < V := by exact_mod_cast hv
  have hf' : (0:ℝ) < n.fib := by exact_mod_cast hf
  cases i <;> cases j <;> cases k <;> cases l <;> simp_all only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte] <;> intro h
  all_goals try linarith
  all_goals try (apply smallTerm_not_int n (0); simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_sub]; linarith; done)
  all_goals try (apply smallTerm_not_int n (V); simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_sub]; linarith; done)
  all_goals try (apply smallTerm_not_int n (- (U : ℤ)); simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_sub]; linarith; done)
  all_goals try (apply smallTerm_not_int n ((V:ℤ) - U); simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_sub]; linarith; done)
  all_goals try (apply bigTerm_not_int n (0); simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_sub]; linarith; done)
  all_goals try (apply bigTerm_not_int n (- (V:ℤ)); simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_sub]; linarith; done)
  all_goals try (apply bigTerm_not_int n (U); simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_sub]; linarith; done)
  all_goals try (apply bigTerm_not_int n ((U:ℤ) - V); simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_sub]; linarith; done)

end A214853

namespace A214853.UnitRoute
open Real
noncomputable section
private def pU : Kˣ := Units.mk0 phi (fun h => goldenRatio_ne_zero (by simpa using congrArg Subtype.val h))
private def qU : Kˣ := Units.mk0 psi (fun h => goldenConj_ne_zero (by simpa using congrArg Subtype.val h))
private def tU : Kˣ := Units.mk0 2 (by norm_num)
private def rU : Kˣ := Units.mk0 root5 (fun h => (by positivity : (√5:ℝ) ≠ 0) (by simpa using congrArg Subtype.val h))
private def coeffs : Fin 4 → Kˣ := ![-rU⁻¹,rU⁻¹,1,-1]
private def vals (n a b : ℕ) : Fin 4 → Kˣ := ![pU^n,qU^n,tU^a,tU^b]
private def generators : Finset Kˣ := by classical exact {pU,qU,tU}
private def G := Subgroup.closure (generators : Set Kˣ)
private theorem memG (n a b : ℕ) (i : Fin 4) : vals n a b i ∈ G := by
  fin_cases i <;> apply Subgroup.pow_mem <;> apply Subgroup.subset_closure <;> simp [generators]
private def term (n a b : ℕ) (i : Fin 4) : ℝ := (((coeffs i : K) * (vals n a b i : K) : K) : ℝ)
private theorem term_eq (n a b : ℕ) : term n a b = ![-(goldenRatio^n / √5),goldenConj^n / √5,(2:ℝ)^a,-(2:ℝ)^b] := by
  have htwo : ((2 : K) : ℝ) = 2 := rfl
  funext i; fin_cases i <;> simp [term, coeffs, vals, pU,qU,tU,rU, div_eq_mul_inv,htwo] <;> ring
private theorem subsums {n a b : ℕ} (hn : 0 < n.fib) (he : n.fib + 2^b + 1 = 2^a) (I : Finset (Fin 4)) (hI : I.Nonempty) :
    ∑ i ∈ I, term n a b i ≠ 0 := by
  classical
  have hsel : decide (0 ∈ I) || decide (1 ∈ I) || decide (2 ∈ I) || decide (3 ∈ I) := by
    obtain ⟨i, hi⟩ := hI; fin_cases i <;> simp_all
  have hh := affine_nondegenerate n (2^a) (2^b) (by positivity) hn he _ _ _ _ hsel
  have hr : ∑ i ∈ I, term n a b i = ∑ i : Fin 4, if i ∈ I then term n a b i else 0 := by simp [Finset.sum_ite_mem]
  rw [hr, Fin.sum_univ_four, term_eq]; simp at hh; push_cast at hh
  by_cases h3 : (3 : Fin 4) ∈ I <;> simpa [sub_eq_add_neg, h3, add_assoc] using hh

private theorem eligibleFinite : {n : ℕ | 0 < n.fib ∧ ∃ a b : ℕ, n.fib + 2^b + 1 = 2^a}.Finite := by
  classical
  have hfg : G.FG := ⟨generators,rfl⟩
  have h := NumberField.finite_setOf_sum_mem_eq_one G hfg coeffs
  let proj := fun x : Fin 4 → Kˣ ↦ ((x 0 : K) : ℝ)
  refine ((h.image proj).preimage (pow_right_strictMono₀ one_lt_goldenRatio).injective.injOn).subset ?_
  rintro n ⟨hn,a,b,he⟩
  refine ⟨vals n a b, ⟨memG n a b, ?_, ?_⟩, ?_⟩
  · apply Subtype.val_injective
    change (K.val (∑ i, (coeffs i : K) * (vals n a b i : K))) = 1
    rw [map_sum]; change ∑ i, term n a b i = 1
    rw [term_eq, Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    have hb := Real.coe_fib_eq n
    have hh : (n.fib : ℝ) + 2^b + 1 = 2^a := by exact_mod_cast he
    rw [sub_div] at hb; linarith
  · intro I hI hh
    apply subsums hn he I hI
    have hz := congrArg K.val hh
    simpa [term] using hz
  · change ((phi ^ n : K) : ℝ) = _
    simp
end
end A214853.UnitRoute

namespace OMA.S_oeis_a214853

/-- Number of `0` bits in the standard binary representation of `m : ℕ`. -/
def binZeroCount (m : ℕ) : ℕ :=
  if m = 0 then 1 else (Nat.digits 2 m).count 0

/-- The set of Fibonacci numbers having exactly one `0` in base 2 (OEIS A214853). -/
def S : Set ℕ :=
  {m : ℕ | (∃ n : ℕ, m = Nat.fib n) ∧ binZeroCount m = 1}

/-- Conjecture: there are only finitely many Fibonacci numbers with a single `0` bit. -/
theorem main : Set.Finite S := by
  classical
  refine (((A214853.UnitRoute.eligibleFinite.image Nat.fib).insert 0)).subset ?_
  rintro m ⟨⟨n,rfl⟩,hc⟩
  by_cases hz : n.fib = 0
  · simp [hz]
  · exact Set.mem_insert_of_mem _ ⟨n, ⟨Nat.pos_of_ne_zero hz, A214853.digit_bridge (by simpa [binZeroCount,hz] using hc)⟩, rfl⟩

end OMA.S_oeis_a214853
#print axioms OMA.S_oeis_a214853.main
