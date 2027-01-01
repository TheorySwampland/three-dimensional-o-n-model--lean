module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Expense

/-! Control the full chart energy with chord-distance units on the unit sphere. Every local outer scale is bounded by the distance to the projection pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (center dist_center balls unitVolume unitVolume_pos)
variable {x : ι → Point 2} {t : ι → ℝ} {y : Point 2} {R : ℝ}

theorem global_bound {l : ι → ℝ} (hz : ‖z‖ = 1)
    (ha : ∀ i, 0 < a i) (ht : ∀ i, a i ≤ unit (x i) * t i)
    (hl : ∀ i, t i ≤ l i) (hp : ∀ i, unit (x i) * l i ≤ dist (chart z (x i)) (-z))
    (hR : 0 < R) (hR' : R ≤ 1) :
    Network.Volume.omega x t (Network.Volume.diameter x l) ≤
      2048 * total (chart z ∘ x) a R + allowance * (R^3)⁻¹ := by
  have h₀ := nonneg (chart z ∘ x) a R
  rcases isEmpty_or_nonempty ι with he|he
  · rw [Network.Volume.omega_empty]
    have := allowance_pos
    positivity
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hd := diameter_bound (x := x) (t := l) hz (ha i)
    (fun j => (hi j (Finset.mem_univ j)).trans ((ht j).trans
      (mul_le_mul_of_nonneg_left (hl j) (unit_pos _).le))) hp
  have hD := Network.Volume.diameter_nonneg x l
  have h := log_lower (chart z ∘ x) ha hR hR' i (chart_norm z _)
  linarith only [large hz ha ht hR hD,compare_cost hD (ha i) hd hR hR' h h₀]

open Network.Flow (Item breadth gaps)

theorem graph_bound {B : ℝ} (hz : ‖z‖ = 1) (hB : 1 ≤ B)
    (w : ι → Item)
    (hp : ∀ i, unit (w i).center * (w i).last B ≤ dist (chart z (w i).center) (-z))
    (hR : 0 < R) (hR' : R ≤ 1) :
    gaps w (breadth B w) ≤ 2048 * total (fun i => chart z (w i).center)
      (fun i => unit (w i).center * (w i).first) R + allowance * (R^3)⁻¹ :=
  global_bound (x := fun i => (w i).center) (t := fun i => (w i).first)
    (l := fun i => (w i).last B) hz
    (fun i => mul_pos (unit_pos _) (w i).first_pos) (fun _ => le_rfl)
    (fun i => (w i).first_le hB) hp hR hR'

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
