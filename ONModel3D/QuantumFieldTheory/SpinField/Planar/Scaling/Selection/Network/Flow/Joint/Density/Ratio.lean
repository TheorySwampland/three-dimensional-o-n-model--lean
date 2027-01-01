module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Couple

/-! A normalized unit at any finite period distance is recovered from
the two printed pairs, including the separate soft and drift gauges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period.Magnetic.Print (Character)
open Filter Mark
open scoped Topology

variable {κ ι J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {u : Wide} {x : (ι → ℝ) → Table.Map F.Tone}
    {V : Family → ℝ} (hV : Steady F.cost F.period_pos o V) (m : ℕ)
    (hn : bounded ((F.couples o m).form V) 1 ≠ 0)
    (hb : |(F.finer m).val| * ‖bounded ((F.gauge hV m hn).form V) ()‖ < 1)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    {χ : ℝ → J} (t : Trace ι J)

include hx h₀ in
theorem ratio (hp : ∀ j, F.fee (F.gaugePair m j) ≤ F.bound)
    (ρ : J →+* ℝ) (hρ : ∀ f, ρ (t.take f) = f 0) (hc : Character χ)
    (he : ∀ i, t.diagram o u x (F.gaugePair m i) =
      χ (if i = 0 then F.ends.unit else F.finer m * F.ends.unit).val * χ F.ends.unit.val) :
    t.take (scalar o u x (F.gauge hV m hn) ()) = χ (F.period^m) := by
  let P := fun i => datum o u x (F.gaugePair m i)
  have hB := pow_pos F.period_pos m
  have h₁ : t.take (P 0) = χ F.ends.unit.val * χ F.ends.unit.val := he 0
  have h₂ : t.take (P 1) = χ ((F.period^m)⁻¹ * F.ends.unit.val) * χ F.ends.unit.val := he 1
  have hu : IsUnit (t.take (P 1)) := by
    rw [h₂]
    exact (hc.unit (mul_pos (inv_pos.mpr hB) F.ends.unit.property)).mul
      (hc.unit F.ends.unit.property)
  have hn₀ : P 1 0 ≠ 0 := by rw [← hρ (P 1)]; exact (hu.map ρ).ne_zero
  have hg := analytic o u hx h₀ (F.gauge hV m hn) ()
  have ha : AnalyticAt ℝ (P 1) 0 := datum_analytic o u hx _
  have hm : t.take (scalar o u x (F.gauge hV m hn) ()) * t.take (P 1) = t.take (P 0) := by
    rw [← t.mul hg ha]
    apply t.congr
    filter_upwards [ha.continuousAt.eventually (eventually_ne_nhds hn₀)] with z hz
    rw [gauge hV m hn hp z]
    exact div_mul_cancel₀ _ hz
  apply hu.mul_right_cancel
  rw [hm,h₁,h₂,hc.mul _ (inv_pos.mpr hB) _ F.ends.unit.property,
    ← mul_assoc,← mul_assoc,mul_comm (χ (F.period^m)),hc.inv hB,one_mul]

open Letter.Period.Magnetic

include hx h₀ in
theorem first (n : ℕ) :
    t.take (fun z => (F.period^m)^n * scalar o u x (F.climb hV m hn hb) n z) =
      t.take (scalar o u x (F.gauge hV m hn) ()) ^ (n+1) := by
  rw [← Print.take_power t (analytic o u hx h₀ (F.gauge hV m hn) ())]
  apply t.congr
  filter_upwards [climb hV m hn hb hx h₀] with z hz
  rw [hz,← mul_assoc,← mul_pow,show (F.finer m).val = (F.period^m)⁻¹ from rfl,
    mul_inv_cancel₀ (pow_pos F.period_pos m).ne',one_pow,one_mul]

include hx h₀ in
theorem zeroth (h₁ : bounded ((F.couples o F.long).form V) 1 ≠ 0)
    (h₂ : |(F.finer F.long).val| * ‖bounded ((F.gauge hV F.long h₁).form V) ()‖ < 1)
    (n : ℕ) :
    t.take (fun z => F.ratio.val^n *
        scalar o u x (F.geometric (F.climb hV F.long h₁ h₂) rfl) n z) =
      t.take (scalar o u x (F.gauge hV F.long h₁) ()) ^ n := by
  rw [← Print.take_power t (analytic o u hx h₀ (F.gauge hV F.long h₁) ())]
  apply t.congr
  filter_upwards [geometric hV hx h₀ h₁ h₂] with z hz
  rw [hz,← mul_assoc,mul_inv_cancel₀ (pow_pos F.ratio.property n).ne',one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
