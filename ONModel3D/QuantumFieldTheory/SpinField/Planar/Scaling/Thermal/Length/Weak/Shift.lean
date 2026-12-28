module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identify
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Stationary

/-! Move the observation to each site of an inner cube. One common
larger free volume and one common remote pin suffice for all moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open XY.Current (moveBond internalBonds mem_internal)
open Ring.Patch (fixed)

variable {β : ℝ} {r N M : ℕ}

def exterior (r M : ℕ) : Finset ↥(box M) :=
  Finset.univ.filter (fun i => (10 : ℝ)*r ≤ ‖i.val‖)

@[simp] theorem mem_exterior {i : ↥(box M)} : i ∈ exterior r M ↔ (10 : ℝ)*r ≤ ‖i.val‖ := by
  simp [exterior]

theorem fixed_translate (hb : 0 ≤ β) (x : ↥(box N)) (S : Finset ↥(box N))
    (hS : ∀ i ∈ S, (11 : ℝ)*r ≤ ‖i.val-x.val‖) (hM : 2*N+r ≤ M)
    (y : ↥(box M)) (hy : y.val ∈ box r) :
    fixed (freeGraph hb (box N)) x S ≤ fixed (freeGraph hb (box M)) y (exterior r M) := by
  let d := y.val - x.val
  have hd : ‖d‖ ≤ (r:ℝ) + N :=
    (norm_sub_le _ _).trans (add_le_add (mem_box_norm.mp hy) (mem_box_norm.mp x.property))
  have hm (z : Site) (hz : z ∈ box N) : d + z ∈ box M := by
    apply Cut.box_subset hM
    rw [mem_box_norm]
    push_cast
    linarith only [hd,mem_box_norm.mp hz,norm_add_le d z]
  let ι : ↥(box N) ↪ ↥(box M) :=
    (Equiv.addLeft d).toEmbedding.subtypeMap (fun z hz => hm z hz)
  have he (e : LatticeBond) (h : e ∈ internalBonds (box N)) :
      moveBond d e ∈ internalBonds (box M) := by
    obtain ⟨hu,hv⟩ := mem_internal.mp h
    have ht : StatisticalMechanics.target (moveBond d e) = d + StatisticalMechanics.target e :=
      add_assoc _ _ _
    exact mem_internal.mpr ⟨hm _ hu,ht.symm ▸ hm _ hv⟩
  let κ : ↥(internalBonds (box N)) ↪ ↥(internalBonds (box M)) :=
    (moveBond d).toEmbedding.subtypeMap (fun e he' => he e he')
  have hι : ι x = y := Subtype.ext (sub_add_cancel _ _)
  rw [← hι]
  refine fixed_embedding _ _ ι κ (fun _ => rfl)
    (fun _ => Subtype.ext (add_assoc _ _ _)) (fun _ => le_rfl) ?_ x
  intro i hi
  rw [mem_exterior]
  change (10 : ℝ)*r ≤ ‖d + i.val‖
  have hh : i.val-x.val = d + i.val - y.val := by unfold d; abel
  have h := hS i hi
  rw [hh] at h
  linarith only [h, norm_sub_le (d + i.val) y.val, mem_box_norm.mp hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
