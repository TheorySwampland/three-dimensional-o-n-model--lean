module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Collar.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar weight can vary with the row. It may read any
spins in an annulus about the first point, with a uniform second
moment. Updating the central cube turns it into a local vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Equator.Rigid (line)
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress (position)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

structure Annular (b : Length.Band) (k : ℕ) (W : Ω → ℝ) (C : ℝ) : Prop where
  continuous : Continuous W
  invariant : ∀ (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) σ, W (rotateConfig U σ) = W σ
  support : DependsOn W (move 0 (box (64*k)) : Set Site)
  exterior : DependsOn W ((move 0 (box k) : Set Site)ᶜ)
  square : (∫ σ, (W σ)^2 ∂(XY.freeState b).toMeasure) ≤ C^2

def weight (b : Length.Band) (a z : Spacing) (W : Ω → ℝ) (r : ℝ) : ℝ :=
  z.val^2 * ∫ σ, W σ * (σ 0).val 0 * (σ (Collision.cell a (axisPoint r))).val 0
    ∂(XY.freeState b).toMeasure

private theorem enlarge {b : Length.Band} {A : Finset Site} {G : Ω → SpinSpace 2}
    {M N : ℝ} (h : Inside b A G 0 M) (hm : M ≤ N) : Inside b A G 0 N :=
  ⟨h.continuous,h.covariant,h.support,h.nonneg.trans hm,h.bound.trans
    (pow_le_pow_left₀ h.nonneg hm 2)⟩

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {k : ℕ → ℕ} {r C : ℝ} {W : ℕ → Ω → ℝ}

private theorem site_limit (ha : Vanishing a) (t : ℝ) :
    Tendsto (fun i => position (a i) (Collision.cell (a i) (axisPoint t)))
      atTop (𝓝 (axisPoint t)) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => Collision.rounded_dist (a i) (axisPoint t)) ha)

theorem annular_limit (h : Realization S b a z P) (hS : IsRawField S)
    (hr : 0 < r) (hC : 0 ≤ C)
    (hk : Tendsto (fun i => (a i).val * k i) atTop (𝓝 0))
    (hpos : ∀ᶠ i in atTop, 1 ≤ k i)
    (hW : ∀ᶠ i in atTop, Annular (b i) (k i) (W i) C) :
    Tendsto (fun i => line P 1 * weight (b i) (a i) (z i) (W i) r -
      line P r * weight (b i) (a i) (z i) (W i) 1) atTop (𝓝 0) := by
  let l := fun i => 64 * k i
  let G := fun i σ => W i σ • q (b i) (k i) σ
  have hy := site_limit h.fine r
  have hv := site_limit h.fine 1
  have hl : Tendsto (fun i => (a i).val * l i) atTop (𝓝 0) := by
    have ht := hk.const_mul 64
    rw [mul_zero] at ht
    refine ht.congr fun i => ?_
    dsimp only [l]
    push_cast
    ring
  obtain ⟨K,hK,hq⟩ := q_bound
  obtain ⟨D,hD,hc⟩ := collar64 h hr hy hv hk hpos
  have hck := zero_le_one.trans hK
  have hcd := zero_le_one.trans hD
  have hG : ∀ᶠ i in atTop, 1 ≤ l i ∧ Inside (b i) (move 0 (box (l i))) (G i) 0
      (C * K * D * leg (XY.freeState (b i)) (l i)) := by
    filter_upwards [hpos,hW,hc] with i hi hwi hci
    obtain ⟨ha,_,_,hm,_,hd⟩ := hci
    have he := pinned_inside ha hwi.continuous hwi.invariant hwi.support hC hwi.square
      (fun σ => hq (b i) (k i) hi hm σ 0)
    refine ⟨show 1 ≤ 64 * k i by omega,enlarge he ?_⟩
    rw [mul_assoc (C*K)]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg hC hck)
  have ht := relative_limit h hS hr hy hv hl (mul_nonneg (mul_nonneg hC hck) hcd) hG
  refine ht.congr' ?_
  filter_upwards [hW,hc] with i hwi hci
  obtain ⟨_,hyi,hvi,_⟩ := hci
  dsimp only [G,weight]
  rw [pinned_mixed (b i) (k i) hyi hwi.continuous hwi.exterior,
    pinned_mixed (b i) (k i) hvi hwi.continuous hwi.exterior]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
