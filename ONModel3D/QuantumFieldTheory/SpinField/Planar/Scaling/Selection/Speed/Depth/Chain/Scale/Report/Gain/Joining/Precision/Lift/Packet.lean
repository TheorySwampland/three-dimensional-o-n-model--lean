module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Forget

/-! When the whole output is used as a single carrier, the
isolated replacement can be made after the letter sum. Its
cost depends on one scalar-sector representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference
open Acceleration.Register (Geometry Packet title output title_singleton singleton_connected reads)
open Translation.Packet (packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {x y : Site} {A M X : Finset Site}
    {D S V : Finset (Finset Site)}

open Activity
open UniqueCFT.Report (Law)

variable {Y G : Type} [Fintype Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Finset (Finset Site) → Finset Site → Y → G) (p : Law Y) (R : G)

def restoreSum (p : Law Y) (d : Y → G) (R : G) (i : Y) :=
  residue p d i + p.mass i • R

theorem restoreSum_total (d : Y → G) : ∑ i, restoreSum p d R i = R := by
  rw [show restoreSum p d R = fun i => residue p d i + p.mass i • R from rfl,
    sum_add_distrib,sum_residue,zero_add,← sum_smul,p.total,one_smul]

theorem restoreSum_cost (d : Y → G) :
    size (restoreSum p d R) ≤ 2 * size d + ‖R‖ := by
  have he : (∑ i, ‖p.mass i • R‖) = ‖R‖ := by
    simp only [norm_smul,Real.norm_of_nonneg (p.positive _).le]
    rw [← sum_mul,p.total,one_mul]
  have ht := sum_le_sum (s := univ) fun i _ =>
    norm_add_le (residue p d i) (p.mass i • R)
  rw [sum_add_distrib,he] at ht
  exact ht.trans (add_le_add (size_residue _ _) le_rfl)

theorem packet_test {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (O : G →ₗ[ℝ] Z)
    (hz : ∀ V, Vacant m M V D → ∀ A : Finset Site,
      A.Nonempty → A = output m (D \ V) → ∑ i, f V A i = 0)
    (he : O R = O (∑ i, f D ∅ i)) (y : Y) :
    O (restoreSum p (scatter m M f D) R y) = O (scatter m M f D y) := by
  rw [restoreSum,residue,scatter_sum _ hz,map_add,map_sub,map_smul,map_smul,
    he,sub_add_cancel]

theorem packet_cost {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ V, Vacant m M V D → size (f V (output m (D \ V))) ≤ C) :
    size (restoreSum p (scatter m M f D) R) ≤ 2 * (2^D.card * C) + ‖R‖ :=
  (restoreSum_cost p R _).trans
    (add_le_add (mul_le_mul_of_nonneg_left (scatter_cost f hc hf) zero_le_two) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
