module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The half-turn kernel

Testing the inverted field with the correct order phase gives one
and the same real kernel on all three pieces. The change of variables
uses the Jacobian of the real Lorentzian inversion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion

open Critical Critical.Reconstruction QFTInfra.Foundation QFTInfra.WightmanAxiom MeasureTheory Complex
open UniqueCFT.Diamond (minkowski)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {x y : Point 2} {Δ c : ℝ} {ρ : ℂ}

def opening (x y : Point 2) :=
  1 + minkowski x x * minkowski y y + 2 * minkowski x (timeMirror y)

theorem opening_eq (x : Point 2) (hy : minkowski y y ≠ 0) :
    minkowski (x - point false y) (x - point false y) = opening x y / minkowski y y := by
  have hs (u v : Point 2) :
      minkowski (u-v) (u-v) = minkowski u u + minkowski v v - 2 * minkowski u v := by
    simp only [minkowski, Pi.sub_apply]
    ring
  rw [hs, point_interval, UniqueCFT.Diamond.minkowski_comm x (point false y),
    point, UniqueCFT.Diamond.minkowski_smul, UniqueCFT.Diamond.minkowski_comm (turn false y),
    show turn false y = timeMirror y by rfl, opening]
  field_simp
  ring

def topKernel (Δ c : ℝ) (x y : Point 2) :=
  c * |opening x y| ^ (-Δ)

def topPair (Δ c : ℝ) (g f : RealTest) : ℂ :=
  ∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * topKernel Δ c x y

theorem top_value (hy : minkowski y y ≠ 0)
    (hp : ρ * orderPhase Δ x (point false y) = 1) :
    (ρ * (|minkowski y y| ^ (-Δ) : ℝ)) * orderedKernel Δ c x (point false y) =
      (topKernel Δ c x y : ℂ) := by
  rw [orderedKernel, mul_mul_mul_comm, hp, one_mul, ← ofReal_mul]
  have h : 0 < |minkowski y y| ^ (-Δ) := Real.rpow_pos_of_pos (abs_pos.mpr hy) _
  rw [opening_eq x hy, abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _), topKernel]
  apply congrArg Complex.ofReal
  field_simp

theorem TwoPoint.top_pair (ht : TwoPoint J Δ c) {f g : RealTest}
    (hf : Inside region f) (h : ∀ y ∈ tsupport ⇑f, minkowski y y ≠ 0)
    (hp : ∀ x ∈ region, ∀ y ∈ tsupport ⇑f, ρ * orderPhase Δ x (point false y) = 1)
    (hg : Inside region g) :
    ⟪leg J 0 g, ρ • leg J 0 (window false Δ hf h)⟫_ℂ = topPair Δ c g f := by
  obtain ⟨hi, he⟩ := ht g (window false Δ hf h) hg.1 (compact false Δ hf h)
  rw [Measure.volume_eq_prod] at hi he
  rw [inner_smul_right, he, integral_prod _ hi, ← integral_const_mul, topPair]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ordered]
  rw [integral_const_mul]
  by_cases hx : x ∈ tsupport ⇑g
  · have hw := window_integral false Δ hf h (fun y => orderedKernel Δ c x y)
    simp only [Complex.real_smul, ofReal_mul] at hw
    rw [hw, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport ⇑f
    · dsimp only
      rw [← top_value (c := c) (h _ hy) (hp x (hg.2 hx) y hy)]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem window_mirror {f : RealTest} (hf : Inside region f)
    (h : ∀ y ∈ tsupport ⇑f, minkowski y y ≠ 0) (x : Point 2) :
    window false Δ hf h x = window true Δ hf h (timeMirror x) := by
  have ht : minkowski (timeMirror x) (timeMirror x) = minkowski x x := by
    simp [timeMirror_apply, QFTInfra.OsterwalderSchraderAxiom.timeReflection, minkowski]
  rw [window_apply, window_apply, point, point, ht]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
end
