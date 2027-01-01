module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Radius
import Mathlib.Tactic.Linarith

/-! Concentric boxes of half-integer radius see precisely the
union of all their half-open strips away from the null faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid

open MeasureTheory Filter Set Critical
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Topology Classical

variable {m n B : ℕ} {R v : ℝ} {D : Finset Site} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def cut (v : ℝ) (D : Finset Site) (m : ℕ) := cube (edge m) ∩ outside v D

theorem union_box (hv : v ≤ 1/2) (m : ℕ) (D : Finset Site) :
    (⋃ i ∈ box m, strip v D i) =ᵐ[volume] cut v D m := by
  have hp : ∀ᵐ x : Point 2, ‖x‖ ≠ edge m := by
    rw [ae_iff]
    simp only [not_not]
    convert Measure.addHaar_sphere volume (0 : Point 2) (edge m) using 2
    ext x
    rw [Metric.mem_sphere,dist_zero_right]
    rfl
  filter_upwards [hp] with x hx
  simp only [mem_iUnion,mem_strip hv,cut,mem_inter_iff]
  constructor
  · rintro ⟨i,hi,hj,hy⟩
    exact ⟨mem_cube.mpr ((near (hj.symm ▸ hi)).lt_of_ne hx),hy⟩
  rintro ⟨he,hy⟩
  exact ⟨_,nearest_in he,rfl,hy⟩

theorem sum_box (hv : v ≤ 1/2) (f : Point 2 → E) (m : ℕ)
    (hf : ∀ i, IntegrableOn f (strip v D i)) :
    (∑ i ∈ box m, ∫ x in strip v D i, f x) = ∫ x in cut v D m, f x := by
  rw [← setIntegral_congr_set (union_box hv m D)]
  refine (integral_biUnion_finset _ (fun _ _ => strip_measurable v D _)
    (fun i _ j _ hij => ?_) (fun i _ => hf i)).symm
  exact Set.disjoint_left.mpr fun _ hi hj =>
    hij (((mem_strip hv).mp hi).1.symm.trans ((mem_strip hv).mp hj).1)

omit [NormedSpace ℝ E] in
theorem cut_integrable (hv : v ≤ 1/2) {f : Point 2 → E} (m : ℕ)
    (hf : ∀ i, IntegrableOn f (strip v D i)) : IntegrableOn f (cut v D m) := by
  rw [IntegrableOn,← Measure.restrict_congr_set (union_box hv m D)]
  exact integrableOn_finset_iUnion.mpr fun i _ => hf i

theorem complement (hv : v ≤ 1/2) (h : D ⊆ box m) :
    (cube (edge m))ᶜ ⊆ outside v D := by
  intro x hx
  by_contra he
  obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp he)
  have ha := mem_box_norm.mp (h hi)
  rw [← embed_norm] at ha
  rw [Metric.mem_ball,dist_eq_norm] at hy
  exact hx (mem_cube.mpr ((norm_le_norm_sub_add x (embed i)).trans_lt
    (by unfold edge; linarith only [ha,hv,hy])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid
end
