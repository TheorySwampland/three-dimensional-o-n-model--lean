module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window

/-! For the initial source the translated graph balls are separated by the integer spacing. No factor depending on their diameter enters the product price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Letter.Period.Magnetic.Placement (translate shift)
open Critical (Spacing)

theorem move_zero (μ : Space F u r {0}) : move F u r 0 μ = μ := by
  have he : (relocate (F := F) (u := u) (r := r) 0) = id := by
    funext w
    apply Subtype.ext
    change translate (r • embed 0) w.val = w.val
    rw [map_zero,smul_zero]
    have h : Letter.Period.Magnetic.Placement.shift 0 = id := by
      funext x
      cases x <;> simp [Letter.Period.Magnetic.Placement.shift]
    rw [Letter.Period.Magnetic.Placement.translate,h]
    rfl
  apply N.ext
  intro f
  rw [move,N.eval_reindex]
  apply congrArg (N.eval _ μ)
  apply Table.ext
  intro x
  rw [N.pre_apply,he]
  rfl

theorem spacing {a b : Site} (hab : a ≠ b) : 1 ≤ ‖embed a - embed b‖ := by
  rw [← map_sub,embed_norm]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [Pi.sub_apply,Int.norm_eq_abs,← Int.cast_abs]
  exact_mod_cast (show 1 ≤ |a i - b i| by
    rcases le_total 0 (a i - b i) with h|h
    · rw [abs_of_nonneg h]
      omega
    rw [abs_of_nonpos h]
    omega)

/-- Use one graph at the origin of each chosen site. -/
def layout (F : Frame κ) (hr : 0 < r) (hv : r/2 ≤ u) (e : Fin l ≃ ↥Y) :
    Support.Layout F (r/2) u r r (fun _ : Fin l => {0}) Y where
  center i := r • embed (e i).val
  scale _ := ⟨1,one_pos⟩
  small _ := le_rfl
  period _ := ⟨0,(zpow_zero _).symm⟩
  inside := by
    intro i x hx
    rw [Finset.mem_singleton.mp hx]
    refine ⟨(e i).val,(e i).property,?_⟩
    simpa only [map_zero,smul_zero,zero_add,sub_self,norm_zero,one_mul] using hv
  apart := by
    intro i j hij x hx y hy
    rw [Finset.mem_singleton.mp hx,Finset.mem_singleton.mp hy]
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    simp only [map_zero,smul_zero,zero_add,one_mul,add_halves,← smul_sub,
      norm_smul_of_nonneg hr.le]
    exact le_mul_of_one_le_right hr.le (spacing hne)

theorem layout_cost (F : Frame κ) (hr : 0 < r) (hv : r/2 ≤ u)
    (e : Fin l ≃ ↥Y) (a : ℝ) : (layout F hr hv e).cost a = Real.exp a := by
  simp [Support.Layout.cost,layout]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
