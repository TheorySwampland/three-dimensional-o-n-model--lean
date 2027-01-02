module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Mount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the real and complex radii before projection to a word or a site.
The physical analytic map into the full column is used to make the real
interval uniform over all directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Filter Metric Network Network.Flow
open scoped Topology Classical

variable {B E J : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : B → E}

theorem common_disk (hx : AnalyticAt ℝ x 0) (δ : J → B) (hd : ∀ i, ‖δ i‖ ≤ 1) :
    ∃ r > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ (i : J) (W : Type) [NormedAddCommGroup W]
      [NormedSpace ℝ W] [CompleteSpace W] (P : E →L[ℝ] W), ‖P‖ ≤ 1 →
        Nonempty (Extension r C (fun t : ℝ => P (x (t • δ i)))) := by
  obtain ⟨K,hK,_,_,hm⟩ := motion hx δ hd
  obtain ⟨R,hR,hx'⟩ := Metric.eventually_nhds_iff.mp hx.eventually_analyticAt
  let r := min R ((1/2)/K)/3
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hr : 0 < r := by unfold r; positivity
  have he : 3*r = min R ((1/2)/K) := by unfold r; ring
  have h₁ : 3*r*K ≤ 1/2 := (le_div_iff₀ hk).mp (he.le.trans (min_le_right ..))
  refine ⟨r,hr,2*K,one_le_mul_of_one_le_of_one_le one_le_two hK,?_⟩
  intro i W _ _ _ P hP
  obtain ⟨g⟩ := hm i W P hP
  refine Extension.of_germ g.original hr h₁ fun t ht => ?_
  have h₂ : dist (t • δ i) 0 < R := by
    rw [dist_zero_right,norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hd i)).trans_lt
      ((mem_ball_zero_iff.mp ht).trans_le (he.le.trans (min_le_left ..)))
  have hl := (hx' h₂).comp_of_eq
    ((ContinuousLinearMap.toSpanSingleton ℝ (δ i)).analyticAt t) rfl
  exact (P.analyticAt _).comp hl

open Letter.Period.Magnetic.Report (Grading)
open Slot (Mass)
variable {κ A : Type} [Fintype A] {F : Frame κ} {u : ℝ} {m : ℕ}

theorem packed_disk (ℓ : ℕ) (G : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect)
    (χ : Wide) {Z : B → A → Mass F u} (hZ : AnalyticAt ℝ Z 0)
    (δ : J → B) (hd : ∀ i, ‖δ i‖ ≤ 1) :
    ∃ r > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ i p j, Nonempty (Extension r C
      (mounted ℓ G hu hp χ (fun t => Z (t • δ i)) p j)) := by
  obtain ⟨r,hr,C,hC,h⟩ := common_disk
    (Precision.Chart.Child.packed_analytic ℓ G hu hp χ hZ) δ hd
  exact ⟨r,hr,C,hC,fun i p j => h i _ (takeAt ℓ p j) (takeAt_bound ℓ p j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
