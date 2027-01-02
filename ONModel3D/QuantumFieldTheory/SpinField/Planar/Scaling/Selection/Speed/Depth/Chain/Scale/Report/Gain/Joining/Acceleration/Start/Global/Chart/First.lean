module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Activation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! All possible first activations are disjoint in the insertion point. The old graph is charged once, and each newly activated letter adds only its own local gap and a fixed cap cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space area)
open Spherical.Pressure.Convolution (inventory entry)
open MeasureTheory Metric
open scoped Classical ENNReal Topology

variable {g v : Graph} {d r : ℝ} {y z : Space}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History (Cloud)
variable {a b : Cloud} {s : ℝ}

open Spherical.Atlas.Gap (outerCost)
open Set

theorem local_area (hz : ‖z‖ = 1) (hs : 0 < s) {E : Set Space} (hE : E ⊆ ball z s) :
    ((s/16)^3)⁻¹ * area.real E ≤ 16^3*outerCost := by
  have he : E ⊆ Atlas.Gap.cover (fun _ : Unit => z) (fun _ => s) s :=
    fun x hx => mem_iUnion.mpr ⟨(),le_rfl,hE hx⟩
  have hu := Atlas.Gap.mass_upper (p := fun _ : Unit => z) (a := fun _ => s)
    hz (fun _ => by rw [dist_self]; exact hs.le) hs
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono (μ := area) he).trans hu)
    (by positivity : 0 ≤ ((s/16)^3)⁻¹)).trans_eq ?_
  field_simp

theorem activation_cost {ι : Type} (a : Cloud) (hd : 0 < d) (g : Graph)
    (v : ι → Graph) (E : ι → Set Space) (z : ι → Space) (s : ι → ℝ)
    (hE : ∀ i, MeasurableSet (E i))
    (hD : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hz : ∀ i, ‖z i‖ = 1) (hs : ∀ i, 0 < s i)
    (hb : ∀ i, E i ⊆ ball (z i) (s i)) (A : Finset ι) :
    (∑ i ∈ A, ∫ y in E i, adaptiveDensity a d (Registration.Patch.union g (v i)) y ∂area) +
      (∫ y in (⋃ i ∈ A, E i)ᶜ, adaptiveDensity a d g y ∂area) ≤
      (d^3)⁻¹ * area.real univ + 3*((Cloud.actual g).add a).cost d +
        ∑ i ∈ A, (16^3*outerCost + 3*(v i).gap (s i/16)) := by
  have hi : Integrable (adaptiveDensity a d g) area := by
    simpa only [adaptiveDensity,integrableOn_univ] using
      inverseCube_integrable hd ((Cloud.actual g).add a) univ
  have hh (i : ι) :
      (∫ y in E i, adaptiveDensity a d (Registration.Patch.union g (v i)) y ∂area) ≤
        (∫ y in E i, adaptiveDensity a d g y ∂area) +
          (16^3*outerCost + 3*(v i).gap (s i/16)) := by
    refine (first_integral a hd (div_pos (hs i) (by norm_num : 0 < (16:ℝ)))
      g (v i) (E i)).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add (local_area (hz i) (hs i) (hb i)) le_rfl)
  refine le_trans (add_le_add (Finset.sum_le_sum (fun i _ => hh i)) le_rfl) ?_
  have hm : MeasurableSet (⋃ i ∈ A, E i) :=
    MeasurableSet.biUnion A.countable_toSet fun i _ => hE i
  rw [Finset.sum_add_distrib,add_right_comm,← integral_biUnion_finset A
    (fun i _ => hE i) (fun _ _ _ _ h => hD h) (fun _ _ => hi.integrableOn),
    integral_add_compl hm hi]
  exact add_le_add (by simpa only [setIntegral_univ] using adaptive_density a hd g univ) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
