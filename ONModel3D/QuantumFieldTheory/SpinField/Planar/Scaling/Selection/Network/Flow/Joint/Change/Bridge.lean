module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template

/-! At the reference law, a mixed arm gives a radial matrix
element between the first inner and the second outer lists. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Critical.Interaction (Kernel)
open Mobius.Table (Kit run stretch stretch_stretch)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius)
open Slot (scale_val Room Placement)

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {F : Frame κ} {H : Frame κ'}
    {N : Tuning κ} {M : Tuning κ'} {K : Kernel 2} {Δ : ℝ}
    {k : Kit κ} {m : Kit κ'}

variable {f : (κ → ℝ) →L[ℝ] Stress.Insertion.Radial.Space (magneticExtension K) Δ} {g : Stress.Insertion.Radial.Space (magneticExtension K) Δ →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {f' : (κ' → ℝ) →L[ℝ] Stress.Insertion.Radial.Space (magneticExtension K) Δ} {g' : Stress.Insertion.Radial.Space (magneticExtension K) Δ →L[ℝ] κ' → ℝ} {D' : (κ' → ℝ) →L[ℝ] κ' → ℝ}


set_option maxHeartbeats 1200000

theorem mixed
    (a : Realization F N K Δ k f g D) (b : Realization H M K Δ m f' g' D')
    (hA : F.protect = H.protect) (i : κ') (j : κ) (n : ℕ) :
    (∑ l : Fin H.ends.count, ∑ r : Fin F.ends.count, H.ends.left i l * F.ends.right j r *
      Flow.reference K Δ k F.protect F.ratio.val (join (H.topWord l Frame.unit.2) (Slot.arm F n (F.lowWord r)))) =
    Flow.entry i j (g'.comp ((Channel.rest (Flow.radial K Δ F.ratio.val) f g D ^ n).comp ((Flow.radial K Δ F.ratio.val).comp f))) := by
  classical
  rw [Flow.entry_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,a.linear.synth_single,b.linear.read]
  have ht : UnitRadius F.ratio.val⁻¹ := ⟨inv_pos.mpr F.ratio.property,
    inv_le_one_of_one_le₀ F.ratio_ge⟩
  have h := a.linear.read_run a.geometry F.ratio_ge (Slot.scale F n).property
    ((Paired.inside (a.linear.inside j)).shrink a.geometry ht) n (b.linear.outside i)
  have hs : (Slot.scale F n).val * F.ratio.val^n = 1 := by
    rw [scale_val,inv_mul_cancel₀ (pow_pos F.ratio.property _).ne']
  rw [hs,stretch_one,stretch_stretch Δ (Slot.scale F n).property ht.1,← scale_step] at h
  conv_lhs at h =>
    rw [← a.prints.inner j,← b.prints.outer i,map_sum]
    simp only [map_smul]
    rw [run_mix]
  have he := mixture_value K (H.ends.left i) (F.ends.right j)
    (fun l => (H.ends.outer l).product Δ H.ends.unit)
    (fun r => run K Δ k F.ratio.val 0 (Slot.scale F n).val n
      (stretch Δ (Slot.scale F (n+1)).val ((F.ends.inner r).product Δ F.ends.unit)))
  rw [Fintype.sum_prod_type] at he
  refine Eq.trans ?_ (he.symm.trans h)
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
  have ho : allLegs (fieldAt Δ) (H.topWord l Frame.unit.2) =
      (H.ends.outer l).product Δ H.ends.unit := Pattern.allLegs_unit _ _ _
  rw [Slot.arm,(scene a.fit b.fit hA l r n).read_middle a.sound,segment,ho,shrink_low,
    Pattern.allLegs_at]

theorem bridge
    (a : Realization F N K Δ k f g D) (b : Realization H M K Δ m f' g' D')
    (hA : F.protect = H.protect) {o : F.Tables} (hv : Steady F.cost F.period_pos o (Flow.reference K Δ k F.protect F.ratio.val))
    {q γ : ℝ} {u : Wide} (h : Room F q u γ) (p : Placement F q) (n : ℕ) :
    (exterior H h o (F.slice o u.width)).comp ((h.advance n).comp (p.column u)) =
      γ^(n+1) • (g'.comp ((Channel.rest (Flow.radial K Δ F.ratio.val) f g D ^ n).comp ((Flow.radial K Δ F.ratio.val).comp f))) := by
  refine matrix_ext fun i j => ?_
  classical
  rw [Flow.entry_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    exterior_advance,F.put_slice,hv u,mixed a b hA]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
