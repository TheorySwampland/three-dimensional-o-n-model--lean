module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Tame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reintroduce the true optical path after estimating the derivative on its
affine tangent. The optical direction is reduced by a fixed polynomial factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}
open Source.Insertion (driveTest)

variable {D E m L B₀ : ℝ} {W : Point 2 → ℝ}

theorem Bench.ratio_bound (h : Bench F P R H A C X M n f g ω b)
    (t : ℝ) (ht : |t| ≤ 1) : |ratio F M f g t| ≤ 1 := by
  have hv := h.segment.positive t ht
  have hp := Frame.mass_one h.segment.free h.segment.smooth hv.toCompactSource hv.nonneg
  rw [ratio,abs_div,abs_of_pos (zero_lt_one.trans_le hp),abs_of_pos h.positive,
    div_le_one h.positive]
  exact h.segment.mass _ ht

theorem Bench.ratio_zero (h : Bench F P R H A C X M n f g ω b)
    (hm : M = C*F.mass f) : ratio F M f g 0 = C⁻¹ := by
  have hp := h.positive
  rw [hm] at hp
  have hf := right_ne_zero_of_mul hp.ne'
  rw [ratio,affine,zero_smul,add_zero,hm,mul_comm,div_mul_eq_div_div,div_self hf,one_div]

theorem Bench.extract (h : Bench F P R H A C X M n f g ω b)
    {Y : (Point 2 → ℝ) → (Point 2 → ℝ) → ℝ}
    {c : Point 2 → ℝ} (hb : b = shrink D c)
    (hm : M = C*F.mass f) (hD : 2 ≤ D)
    (hx : X^103 * D^100 ≤ D^(n+1)) (hr : Recovery n C K L)
    (he : Contact (fun t => Y (F.source W (affine ω b t)) (affine ω b t))
      (fun t => Y (affine f g t) (affine ω b t)))
    (hs : ∀ t, |t| ≤ 1 → |Y (affine f g t) (affine ω b t)| ≤ K / D^100)
    (hj : Jet (n+1) (X^103) (weighted F M f g ω b Y)) :
    ∃ d, HasDerivAt (fun t => Y (F.source W (affine ω c t)) (affine ω c t)) d 0 ∧
      |d| ≤ L / D := by
  obtain ⟨d,h₁,h₂⟩ := he.slope
  have ht := hr hD (zero_le_one.trans h.radius.one) hx h₂ h.measure
    (h.ratio_zero hm) hs h.ratio_bound hj
  refine ⟨_,?_,ht⟩
  have hv := (hasDerivAt_id' (0:ℝ)).mul_const (D^10)
  rw [one_mul] at hv
  let G := fun t => Y (F.source W (affine ω b t)) (affine ω b t)
  have hs' : HasDerivAt G d (0*D^10) := by rw [zero_mul]; exact h₁
  refine (hs'.comp 0 hv).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have hp : 0 < D := by linarith only [hD]
  have ha : affine ω b (t*D^10) = affine ω c t := by
    rw [affine,affine,hb,shrink,smul_smul,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  simp only [Function.comp_apply,G,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
