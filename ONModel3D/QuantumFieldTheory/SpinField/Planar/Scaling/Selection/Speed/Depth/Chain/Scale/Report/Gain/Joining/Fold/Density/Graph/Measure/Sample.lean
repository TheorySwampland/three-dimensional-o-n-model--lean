module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Primitive

/-! A finite set of underlying directions controls substitution of every scalar series. The choice of this set is independent of all observed atoms and of the trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open WordJet PowerSeries Finset
open Lag (replace replace_path replace_constant replace_mul line_zero)
open Arm (Graded)

open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {R : FormalMultilinearSeries ℝ X X} {f : X → Direction}
    {k : ℕ}

open Reconcile.Rebase (price)
open Lag.Panel (compositionPrice unit_input)
variable {x : X} {r : ℕ}

def directions (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (k : ℕ) : Finset X :=
  insert 0 ((range (k+1)).biUnion fun d => univ.image (Arm.sample X d).point)

theorem directions_nonempty (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (k : ℕ) : (directions X k).Nonempty :=
  ⟨0,mem_insert_self ..⟩

theorem small {z : X} (h : z ∈ directions X k) : ‖z‖ ≤ 1 := by
  rcases mem_insert.mp h with rfl | h
  · simp
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact (Arm.sample X d).small i

theorem sampled (T : FormalMultilinearSeries ℝ X X) (f : X → Direction) (k : ℕ)
    (hx : ‖x‖ ≤ 1) :
    ∃ y ∈ directions X k, testNorm k 1 (replace T f x) ≤ price T k * testNorm k 1 (f y) := by
  obtain ⟨y,hy,hm⟩ := exists_max_image (directions X k) (fun y => testNorm k 1 (f y))
    (directions_nonempty X k)
  have hv (d : ℕ) (hd : d ≤ k) :
      ‖Arm.represent f d‖ ≤ ‖(Arm.sample X d).restore‖ * testNorm k 1 (f y) := by
    refine ((Arm.sample X d).restore.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (apply_nonneg ..)).mpr fun i => ?_) (norm_nonneg _))
    have he : (Arm.sample X d).point i ∈ directions X k :=
      mem_insert_of_mem (mem_biUnion.mpr
        ⟨d,mem_range_succ_iff.mpr hd,mem_image_of_mem _ (mem_univ i)⟩)
    refine le_trans ?_ (hm _ he)
    rw [Screen.norm_sum]
    exact single_le_sum (f := fun d' => |coeff d' (f ((Arm.sample X d).point i))|)
      (fun _ _ => abs_nonneg _) (mem_range_succ_iff.mpr hd)
  refine ⟨y,hy,?_⟩
  rw [Screen.norm_sum,price,sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [replace,Profile.ray,coeff_mk,← Real.norm_eq_abs]
  refine (unit_input _ hx).trans ?_
  rw [FormalMultilinearSeries.comp,compositionPrice,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  refine ((Arm.represent f).compAlongComposition_norm T c).trans ?_
  rw [mul_right_comm _ (∏ i, ‖T (c.blocksFun i)‖)]
  exact mul_le_mul_of_nonneg_right (hv _ (c.length_le.trans (mem_range_succ_iff.mp hn)))
    (prod_nonneg fun _ _ => norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
