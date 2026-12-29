module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Pair

/-! At any fixed positive height every vector is approximated by a
finite sum of individual thermal modes. The loss is measured in the
real plane Hilbert norm before passing to the lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics
open Selection.Threshold (Fiber level)
open Detection.Mixing (RegularHeat multiplier)
open Detection.Positive.Cross (Space Frame)
open Detection.Positive.Transfer (plane)
open Delete.Exterior (Motion)
open scoped Topology InnerProductSpace

variable {P : Fiber} [CompleteSpace P.E] {t δ : ℝ}

theorem finite_modes (S : Motion P) (hh : RegularHeat P) (ht : 0 < t)
    (y : P.E) (hδ : 0 < δ) :
    ∃ (r : ℕ) (e : Fin r → ℝ) (x : Fin r → P.E),
      (∀ k, x k ∈ level P.heat (e k)) ∧
      ‖y - ∑ k, S.terminal (2*t) (x k)‖ < δ := by
  classical
  obtain ⟨_,⟨x,_,rfl⟩,hx⟩ :=
    Metric.mem_closure_iff.mp (S.test_dense hh ht y) _ (half_pos hδ)
  obtain ⟨w,hw⟩ := hh.resolve x
  have he : HasSum w.mode x := by
    simpa only [hw,multiplier,pow_zero,Real.one_rpow,one_smul] using w.expansion 0
  obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp ((S.terminal (2*t)).hasSum he)
    _ (half_pos hδ)).exists
  let f := (Fintype.equivFin ↥s).symm
  refine ⟨_,fun j => (f j).val,fun j => w.mode (f j).val,fun _ => w.eigen _,?_⟩
  rw [← dist_eq_norm]
  refine (dist_triangle _ (S.terminal (2*t) x) _).trans_lt ?_
  have hf : ∑ j, S.terminal (2*t) (w.mode (f j).val) =
      ∑ i ∈ s, S.terminal (2*t) (w.mode i) := by
    rw [← Finset.sum_attach s,Finset.attach_eq_univ]
    exact Equiv.sum_comp f (fun i : ↥s => S.terminal (2*t) (w.mode i.val))
  rw [hf,dist_comm (S.terminal _ x)]
  exact (add_lt_add hx hs).trans_eq (add_halves _)

theorem volume_gap {r : ℕ} {Y : Reading} {Z : Fin r → Reading} {v : Space}
    {w : Fin r → Space} (hv : ⇑v =ᵐ[vacuum] predictOld (plane 0) Y)
    (hw : ∀ k, ⇑(w k) =ᵐ[vacuum] predictOld (plane 0) (Z k)) :
    (∫ σ, (predictOld (plane 0) Y σ -
      ∑ k, predictOld (plane 0) (Z k) σ)^2 ∂vacuum) = ‖v - ∑ k, w k‖^2 := by
  have hs : ∀ᵐ σ ∂vacuum, ∀ k, w k σ = predictOld (plane 0) (Z k) σ :=
    ae_all_iff.mpr hw
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv,hs,Lp.coeFn_sub v (∑ k, w k),Lp.coeFn_finsetSum Finset.univ w]
    with σ hv' hw' hd hs'
  rw [Real.inner_apply,hd,Pi.sub_apply,hv',hs',Finset.sum_apply]
  simp only [hw',sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
