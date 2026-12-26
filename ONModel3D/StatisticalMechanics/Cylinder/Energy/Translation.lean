module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Fourier

/-! Translation twists of model heat traces and their momentum
selectors. The empty selector reads the entire trace at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Copy

variable {N d L : ℕ+} {R : Action N d} {r : ℕ}

def extract (p : Option Momentum) (f : Square L → ℂ) : ℂ :=
  match p with
  | none => f 0
  | some k => coeff (reduce L k) f

def translated (R : Action N d) (r : ℕ) (y : Square L) : ℂ :=
  ∑' a : Occupation, (term R r a : ℂ) * phase (reduce L (totalMomentum a)) y

theorem translated_sum (hR : IsType R) (hr : 0 < r) (y : Square L) :
    HasSum (fun a : Occupation => (term R r a : ℂ) * phase (reduce L (totalMomentum a)) y)
      (translated R r y) := by
  apply Summable.hasSum
  refine (term_summable hR hr).of_norm_bounded ?_
  intro a
  rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (term_nonneg _ _ _)]

theorem extract_sum {ι : Type*} (p : Option Momentum) {f : ι → Square L → ℂ} {g : Square L → ℂ}
    (h : ∀ y, HasSum (fun i => f i y) (g y)) :
    HasSum (fun i => extract p (f i)) (extract p g) := by
  cases p with
  | none => exact h 0
  | some k => exact coeff_sum _ h

theorem extract_dist (p : Option Momentum) {f g : Square L → ℂ} {ε : ℝ}
    (h : ∀ y, ‖f y - g y‖ < ε) : ‖extract p f - extract p g‖ < ε := by
  cases p with
  | none => exact h 0
  | some k => exact coeff_dist _ h

theorem extract_mul (p : Option Momentum) (c : ℂ) (f : Square L → ℂ) :
    extract p (fun y => c * f y) = c * extract p f := by
  cases p with
  | none => rfl
  | some k => exact coeff_mul _ _ _

theorem extract_phase (L : ℕ+) (p : Option Momentum) (f : Occupation → ℂ) (a : Occupation) :
    extract p (fun y => f a * phase (reduce L (totalMomentum a)) y) =
      {a : Occupation | MatchesResidue L p a}.indicator f a := by
  cases p with
  | none =>
    rw [Set.indicator_of_mem (show MatchesResidue L none a from by simp [MatchesResidue])]
    simp [extract]
  | some k =>
    simp only [extract, coeff_phase]
    by_cases h : reduce L (totalMomentum a) = reduce L k
    · have he : MatchesResidue L (some k) a := by simpa [MatchesResidue] using h
      rw [ite_eq_left h, Set.indicator_of_mem he]
    have he : ¬MatchesResidue L (some k) a := fun hs => h (hs k rfl)
    rw [ite_eq_right h, Set.indicator_of_notMem he]

theorem extract_translated (hR : IsType R) (L : ℕ+) (p : Option Momentum) (hr : 0 < r) :
    extract p (translated (L := L) R r) = (periodic L R p r : ℂ) := by
  let S := {a : Occupation | MatchesResidue L p a}
  let f (a : Occupation) (y : Square L) :=
    (term R r a : ℂ) * phase (reduce L (totalMomentum a)) y
  change _ = ((∑' a : S, term R r a.val : ℝ) : ℂ)
  rw [← (extract_sum p (f := f) (translated_sum hR hr)).tsum_eq, Complex.ofReal_tsum,
    tsum_subtype S (fun a => (term R r a : ℂ))]
  exact tsum_congr (extract_phase L p (fun a => (term R r a : ℂ)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
