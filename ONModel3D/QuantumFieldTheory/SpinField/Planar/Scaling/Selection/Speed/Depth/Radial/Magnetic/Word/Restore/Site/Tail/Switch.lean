module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Cut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace one bounded point approximation against a product of remaining
points and fixed smooth probes. Only the clipped middle term uses separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open MeasureTheory Filter
open Meet.Marker (Second)
open Meet.Calibration (second_of_norm square_eq pairing enlarge)
open scoped Classical Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h q u : Ω → ℝ}
    {a b c C T : ℝ} {k : ℕ}

private theorem plus {F G X Y : Ω → ℝ} (h₁ : Integrable (F*G) μ) (h₂ : Integrable (X*Y) μ) :
    (∫ ω, F ω * G ω ∂μ) + (∫ ω, X ω * Y ω ∂μ) =
      ∫ ω, F ω * G ω + X ω * Y ω ∂μ := (integral_add h₁ h₂).symm

private theorem minus {F G X : Ω → ℝ} (h₁ : Integrable (F*X) μ) (h₂ : Integrable (G*X) μ) :
    (∫ ω, F ω * X ω ∂μ) - (∫ ω, G ω * X ω ∂μ) =
      ∫ ω, F ω * X ω - G ω * X ω ∂μ := (integral_sub h₁ h₂).symm

theorem exchange (hh : Measurable h)
    (hf : MemLp f 2 μ) (hq : MemLp q 2 μ) (hu : MemLp u 2 μ)
    (hS : Second μ g b) (hQ : Second μ (q*g) C)
    (h₁ : Second μ (h-keep T h) a) (h₂ : Second μ ((h-keep T h)*f) c)
    {e : ℝ} (he : Second μ (q-u) e)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hC : 0 ≤ C) (hT : 0 ≤ T) (h₀ : 0 ≤ e)
    (hp : (∫ ω, u ω * (keep T h*g) ω ∂μ) = ∫ ω, f ω * (keep T h*g) ω ∂μ) :
    |(∫ ω, h ω * (q ω * g ω) ∂μ) - ∫ ω, h ω * (f ω * g ω) ∂μ| ≤
      a*C + e*(T*b) + c*b := by
  let V := keep T h*g
  have hV : Second μ V (T*b) := cut_second hh hT hS hb
  have hq' : (∫ ω, h ω * (q ω * g ω) ∂μ) =
      (∫ ω, (h-keep T h) ω * (q*g) ω ∂μ) + ∫ ω, q ω * V ω ∂μ := by
    rw [plus (h₁.1.integrable_mul hQ.1) (hq.integrable_mul hV.1)]
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    simp only [V,Pi.mul_apply,Pi.sub_apply]
    ring
  have hf' : (∫ ω, h ω * (f ω * g ω) ∂μ) =
      (∫ ω, ((h-keep T h)*f) ω * g ω ∂μ) + ∫ ω, u ω * V ω ∂μ := by
    rw [show (∫ ω, u ω * V ω ∂μ) = ∫ ω, f ω * V ω ∂μ from hp,
      plus (h₂.1.integrable_mul hS.1) (hf.integrable_mul hV.1)]
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    simp only [V,Pi.mul_apply,Pi.sub_apply]
    ring
  have hm : |(∫ ω, q ω * V ω ∂μ) - ∫ ω, u ω * V ω ∂μ| ≤ e*(T*b) := by
    rw [minus (hq.integrable_mul hV.1) (hu.integrable_mul hV.1)]
    simp only [← sub_mul]
    exact pairing he hV h₀ (mul_nonneg hT hb)
  rw [hq',hf',show ∀ x y z w : ℝ, x+y-(z+w)=x+(y-w)-z from fun _ _ _ _ => by ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (pairing h₁ hQ ha hC) hm)) (pairing h₂ hS hc hb))

theorem switch (hh : Measurable h) (hf : Powers μ f) (hq : MemLp q 2 μ)
    (hu : MemLp u 2 μ) (hS : Second μ g b) (hQ : Second μ (q*g) C)
    (h₁ : Second μ (h^(k+1)) a) (h₂ : Second μ (h^(k+1)*f) c)
    {e : ℝ} (he : Second μ (q-u) e)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hC : 0 ≤ C) (hT : 0 < T) (h₀ : 0 ≤ e)
    (hp : (∫ ω, u ω * (keep T h*g) ω ∂μ) = ∫ ω, f ω * (keep T h*g) ω ∂μ) :
    |(∫ ω, h ω * (q ω * g ω) ∂μ) - ∫ ω, h ω * (f ω * g ω) ∂μ| ≤
      ((T^k)⁻¹*a)*C + e*(T*b) + ((T^k)⁻¹*c)*b :=
  exchange hh hf.mem hq hu hS hQ (lost_second hh hT h₁ ha)
    (lost_extra hh hT hf.1 h₂ hc) he (by positivity) hb (by positivity) hC hT.le h₀ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
