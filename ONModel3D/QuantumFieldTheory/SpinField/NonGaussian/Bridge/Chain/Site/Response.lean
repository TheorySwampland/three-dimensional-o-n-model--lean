module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Result

/-! Read legs, arms and pairs of legs at a site as spin expectations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed Prediction Projection
open StatisticalMechanics.PhaseDiagram
open scoped ENNReal Topology ComplexConjugate
variable {P : Type}

namespace Place
variable (B : Place P) (x : B.I) {a a' ψ b : B.I → ℝ}

/-- The spin expectation of the real part of f. -/
def spin (f : (B.I → Circle) → ℂ) : ℝ :=
  StatisticalMechanics.LeeYang.mean (LY.energy B.graph 1) fun σ => (f (XY.points B.I σ)).re

/-- The spin at the site x. -/
abbrev here (z : B.I → Circle) : ℂ := Clone.amplitude 1 z x

theorem spin_word (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (α β m k : ℕ) :
    B.spin (fun z => conj (B.here x z)^k * (planar a 1 z^α * (charge ψ z^m * conj (planar b 1 z)^β))) =
      nu B.graph (word B.graph a ψ b α β m 0 (legsAt x k)) := by
  have h := (reads_word (g := B.graph) ha hψ hb α β m 0 (legsAt x k)).2.2 1
  simp only [one_mul,Complex.one_re] at h
  rw [nu,← h]
  refine congrArg (StatisticalMechanics.LeeYang.mean _) (funext fun σ => congrArg Complex.re ?_)
  simp only [term_legs,Clone.term_zero,mul_one]
  ring

theorem zero_word (a ψ b : B.I → ℝ) : zeroth B.graph a ψ b 0 0 0 = Z B.graph := by
  funext s
  simp only [zeroth,word,tally,lab,dbl,add_zero,seen_zero]

/-- A leg is the expectation of the spin at x against the window. -/
theorem spin_leg (ha : 0 ≤ a) : B.single x * B.spin (fun z => conj (B.here x z) * planar a 1 z) =
    B.legMass x a := by
  have h := B.spin_word x ha (ψ := 0) (b := 0) le_rfl le_rfl 1 0 0 1
  simp only [pow_one,pow_zero,mul_one] at h
  rw [h,legsAt_one,← legMass_eq ha]
  refine congrArg (B.single x * ·) (congrArg ENNReal.toReal (congrArg (· / _) ?_))
  refine (first_eq B.graph a 0 0 1 0 0 x zero_le_one).trans ?_
  rw [show (1:ℕ)-1 = 0 from rfl,zero_word]
  simp

/-- An arm is half of the expectation with one double charge. -/
theorem spin_arm (hψ : 0 ≤ ψ) (hb : 0 ≤ b) :
    B.single x * (B.spin (fun z => conj (B.here x z) * (charge ψ z * conj (planar b 1 z)))/2) =
      B.armMass x ψ b := by
  have h := B.spin_word x (a := 0) le_rfl hψ hb 0 1 1 1
  simp only [pow_one,pow_zero,one_mul] at h
  rw [h,legsAt_one,← armMass_eq hψ hb]
  refine congrArg (B.single x * ·) ?_
  rw [div_eq_iff two_ne_zero,mul_comm]
  refine nu_scale 2 ?_
  refine (first_eq B.graph 0 ψ b 0 1 1 x zero_le_one).trans ?_
  rw [show (1:ℕ)-1 = 0 from rfl,zero_word]
  simp

/-- Two legs are half of the expectation of two equal spins at x. -/
theorem spin_pair (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    B.double x * (B.spin (fun z => conj (B.here x z)^2 * (planar a 1 z * planar a' 1 z))/2) =
      B.legLeg x a a' := by
  let g := B.graph
  have hZ := measurable_Z g
  have h := (Reads.sum Finset.univ ha' fun c => reads_word (g := g) ha (ψ := 0) (b := 0) le_rfl
    le_rfl 1 0 0 (Pi.single c 1) (legsAt x 2)).2.2 1
  simp only [one_mul,Complex.one_re] at h
  have hv : B.spin (fun z => conj (B.here x z)^2 * (planar a 1 z * planar a' 1 z)) =
      (∑ c, ENNReal.ofReal (a' c) * (word g a 0 0 1 0 0 (Pi.single c 1) (legsAt x 2) 1 /
        Z g 1)).toReal := by
    rw [← h]
    refine congrArg (StatisticalMechanics.LeeYang.mean _) (funext fun σ => congrArg Complex.re ?_)
    simp only [term_legs,pow_one,pow_zero,one_mul]
    have hc (c : B.I) : Clone.term 1 (Pi.single c 1) 0 (XY.points B.I σ) =
        Clone.amplitude 1 (XY.points B.I σ) c := by
      have := term_plus (0 : B.I → ℕ) 0 (XY.points B.I σ) c
      rwa [zero_add,Clone.term_zero,mul_one] at this
    simp only [hc]
    rw [planar.eq_1 a',Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hs : ∑ c, ENNReal.ofReal (a' c) * word g a 0 0 1 0 0 (Pi.single c 1) (legsAt x 2) 1 =
      (2:ℕ) * act (mix g (spot x) a) (act (mix g (spot x) a') (Z g)) 1 := by
    rw [legsAt_two,extra_second g a 0 0 a' 1 0 0 x zero_le_one,Nat.cast_zero,zero_mul,zero_add,
      act_comm _ _ hZ,mix_flip g a' (spot x) (measurable_word ..)]
    refine congrArg (2 * ·) (Marks.congr _ zero_le_one fun r hr _ => ?_)
    refine (first_eq g a 0 0 1 0 0 x hr).trans ?_
    rw [show (1:ℕ)-1 = 0 from rfl,zero_word]
    simp [g]
  rw [hv,← legLeg_eq ha ha']
  refine congrArg (B.double x * ·) ?_
  rw [div_eq_iff two_ne_zero,mul_comm]
  simp only [← mul_div_assoc]
  rw [← ENNReal.sum_div,hs,mul_div_assoc,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  rfl
end Place

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
