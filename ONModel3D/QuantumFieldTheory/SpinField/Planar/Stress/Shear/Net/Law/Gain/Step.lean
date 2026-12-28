module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Transfer

/-! One change of cutoff on the stationary continuum grid. The inputs
are absolute first moments of individual score cumulants. Every
Taylor weight, local square norm and counting factor is handled here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain
open Critical.Interaction (Scales Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)
open Sensor (table intensity measurement)

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {M L : ℝ} (hle : L ≤ M) (Δ : ℝ) (a : Spacing) (x : Point 2) (μ : FieldLaw 2)

variable {Δ μ W H k hk hle a x} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    {C F E : ℝ} {ψ : RealTest}

theorem Agreement.bound (hg : Agreement W H k hk hle Δ a x μ E)
    (hL : 1 ≤ L) (he : 0 ≤ E) (hm : RegularLaw μ) (hw : Reconstructs μ N J)
    (hd : Scales μ Δ) (hs : Taylor.Smooth ψ C F) (j : Fin 3) :
    let D := table W H k hk M Δ a x
    let U := table W H k hk L Δ a x
    let w := Taylor.weights D ψ a.val x j
    let v := Taylor.weights U ψ a.val x j
    (∫ t, ∫ ω, |(D t).rootRead μ M (w t) ω - (U t).rootRead μ L (v t) ω|
      ∂μ.toMeasure ∂(Grid.Net.law H).toMeasure) ≤
        firstPrice k (Taylor.coefficient C F j) * (a.val*M)^j.val * M^12 * E := by
  have hT := hs.valid (Sensor.design W H k hk a x (hL.trans hle) hm hw hd) a.property j
  have hU := hs.valid (Sensor.design W H k hk a x hL hm hw hd) a.property j
  exact (root_mean hU.scale hle hT.limit hU.limit he he (Sensor.trim W H k hk Δ a x hle hL)
    hT.bounded hU.bounded (Sensor.retain_weight W H k hk Δ a x hle ψ j)
    (hg.near 2 le_rfl (by decide)) (hg.near 3 (by decide) le_rfl)
    (hg.far 2 le_rfl (by decide)) (hg.far 3 (by decide) le_rfl)).trans
    (price_le hk hL hle (hs.coefficient_pos j).le he a j.val)

private theorem fourth {A : Type} [MeasurableSpace A]
    {D : A → Table (Grid.Net.Index k L)} {v : A → Weight (Grid.Net.Index k L)}
    {c B r R : ℝ} (hk : 1 ≤ (k:ℝ)) (hL : 1 ≤ L) (hlm : L ≤ M) (a : Spacing) (j : ℕ)
    (hp : ValidPlan μ D x r c B L (R*(a.val*L)^j) v) (t : A) :
    Fourth μ.toMeasure ((D t).rootRead μ L (v t))
      (rootPrice k c B R * M^90 * ((a.val*M)^j)^4) := by
  have hc := (hp.valid t).rate
  have hB := (hp.valid t).bound
  have hn := rootPrice_nonneg k hc hB R
  have ha : 0 < a.val := a.property
  refine (root (hp.valid t) (hp.bounded t)).mono
    ((physical_cost hk hc hB hL R ((a.val*L)^j)).trans ?_)
  rw [mul_right_comm]
  gcongr

def amplitude (k : ℕ) (c B D R : ℝ) :=
  (k:ℝ)^3 * Real.sqrt (firstPrice k R * D + 16 * rootPrice k c B R)

theorem Agreement.step {D q : ℝ}
    (hg : Agreement W H k hk hle Δ a x μ (D*Real.exp (-3*q)))
    (hL : 1 ≤ L) (he : 0 ≤ D) (hm : RegularLaw μ) (hw : Reconstructs μ N J)
    (hd : Scales μ Δ) (hs : Taylor.Smooth ψ C F) (j : Fin 3) :
    let B := Sensor.bound W k μ
    let R := Taylor.coefficient C F j
    ‖measurement W H k hk M Δ a x μ ψ j - measurement W H k hk L Δ a x μ ψ j‖ ≤
      amplitude k (Signal.rate B) (max 2 B) D R * a.val⁻¹^3 * (a.val*M)^j.val *
        M^45 * Real.exp (-q) := by
  let R := Taylor.coefficient C F j
  let B := Sensor.bound W k μ
  let T := rootPrice k (Signal.rate B) (max 2 B) R
  have ha : 0 < a.val := a.property
  have hM := hL.trans hle
  have hT := hs.valid (Sensor.design W H k hk a x hM hm hw hd) ha j
  have hU := hs.valid (Sensor.design W H k hk a x hL hm hw hd) ha j
  have hf : 0 ≤ firstPrice k R := firstPrice_nonneg k (hs.coefficient_pos j).le
  have ht := transfer hm hT hU (fourth hk hM le_rfl a j.val hT)
    (fourth hk hL hle a j.val hU) (by positivity) (intensity k a) q
    (P := (Grid.Net.law H).toMeasure) (E := firstPrice k R * D * M^90)
    ((hg.bound hL (by positivity) hm hw hd hs j).trans (by
      change firstPrice k R * (a.val*M)^j.val * M^12 * (D*Real.exp (-3*q)) ≤ _
      calc
        _ ≤ firstPrice k R * (a.val*M)^j.val * M^90 * (D*Real.exp (-3*q)) := by gcongr; norm_num
        _ = _ := by ring))
  refine ht.trans_eq ?_
  change |intensity k a| * (a.val*M)^j.val * Real.exp (-q) *
      Real.sqrt (firstPrice k R * D * M^90 + 8*(T*M^90+T*M^90)) = _
  rw [show firstPrice k R * D * M^90 + 8*(T*M^90+T*M^90) =
      (firstPrice k R * D + 16*T) * (M^45)^2 by ring,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ M^45),
    abs_of_nonneg (Sensor.intensity_nonneg _ _)]
  unfold intensity amplitude
  dsimp only [T,R,B]
  ring

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
