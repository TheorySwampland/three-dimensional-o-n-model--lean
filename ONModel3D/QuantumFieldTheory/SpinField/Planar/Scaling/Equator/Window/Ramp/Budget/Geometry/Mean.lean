module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Cell

/-! Ordinary bridge averaging for the actual finite public experiment.
The exceptional words can be chosen separately for each endpoint pair,
while the retained set only uses the original public sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset StatisticalMechanics MeasureTheory
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary)
open scoped ENNReal

variable {c : Site} {J U V D Λ : Finset Site} {R r k : ℕ} {L δ P : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The spatial conclusion of the occupation-time argument. -/
def Crosses (ν : ProbabilityMeasure (SpinConfiguration 2)) (g : Gap c R D)
    (J V Λ : Finset Site) (r : ℕ) (L δ : ℝ) : Prop :=
  ∀ x y : ↥Λ, x.val ∈ g.left.band → y.val ∈ g.right.band →
    ∃ S : Set (List ↥Λ),
      (∑' a, S.indicator (ordinary (freeGraph betaChi_pos.le Λ) 1 x y) a) ≤
        ENNReal.ofReal δ * ENNReal.ofReal (twoPoint ν (y.val-x.val)) ∧
      ∀ a ∉ S, (∀ i ∈ a, i.val ∉ J) → L ≤ (visited r V a).card

theorem mean (hν : IsFreeBoundaryState betaChi ν) (g : Gap c R D)
    (hR : 1 ≤ R) (hr : 0 < r) (hk : 0 < k) (hv : V ⊆ U)
    (ht : move c (box (2*R)) ⊆ Λ) (hδ : 0 ≤ δ)
    (hp : δ + Real.exp (-(L / (k:ℝ)^3 / 2^27)) ≤ P)
    (hc : Crosses ν g J V Λ r L δ) :
    Bridge.Mean ν (law hk (blocks r k U)) g.left.band g.right.band
      (fun ω => J ∪ observed r V ω) Λ R P := by
  refine Bridge.Mean.of_walk hν (fun _ => (Set.to_countable _).measurableSet) hR
    ((add_nonneg hδ (Real.exp_pos _).le).trans hp) (Bridge.band_cover g.left)
    (Bridge.band_cover g.right) ht ?_
  intro x y hx hy
  obtain ⟨S,he,ha⟩ := hc x y hx hy
  exact (Bridge.Walk.split hν x y S hδ (Real.exp_pos _).le he
    (fun a _ h => clear_le hr hk hv a (ha a h))).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hp) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
