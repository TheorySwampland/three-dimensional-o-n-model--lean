module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Strip.Layer.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Spectrum

/-! The column layer is the physical strip layer after relabeling its
spin tables and the two open lines. This relabeling preserves the reflected norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Balance (reflected)
open Balance.Heat.Board
open Balance.Joint
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical Kronecker Matrix.Norms.L2Operator

private theorem strip_legs (n : ℕ) (m L : ℕ+) (u v : Flat.Layer n m L) :
    Layer.legs n (stripTableEquiv n m L u) (stripTableEquiv n m L v) = Layer.legs n u v := by
  unfold Layer.legs
  exact Fintype.prod_equiv (stripLayerIndex m L) _ _ fun _ => rfl

private theorem strip_mark_legs (n : ℕ) (m L : ℕ+) (u : Flat.Layer n m L) (a : Column.Layer.Face n L) :
    Layer.openLegs n ((strip m L).bind 1) ((strip m L).bind 0)
      (stripTableEquiv n m L u) (stripMarkEquiv n m L a) =
      Layer.legs n (u ∘ Column.Layer.bind m L) a := by
  have : IsEmpty ((strip m L).Cut 1) := ⟨fun x => (stripCutOne m L x).elim⟩
  unfold Layer.openLegs Layer.legs
  rw [Fintype.prod_empty,one_mul]
  refine Fintype.prod_equiv (stripFaceIndex m L) _ _ fun x => ?_
  change Layer.gram n (u (stripLayerIndex m L ((strip m L).bind 0 x)))
      (a (stripFaceIndex m L x)) =
    Layer.gram n (u (Column.Layer.bind m L (stripFaceIndex m L x))) (a (stripFaceIndex m L x))
  rw [strip_bind_index]

set_option maxHeartbeats 600000 in
theorem strip_layer (n : ℕ) (m L : ℕ+) (a : Column.Layer.Face n L) :
    Column.Layer.layer n m L a =
      ((strip m L).layer n (stripMarkEquiv n m L a)).submatrix
        (stripTableEquiv n m L) (stripTableEquiv n m L) := by
  apply _root_.Matrix.ext
  intro u v
  let f (w : Flat.Layer n m L) : ℝ :=
    Column.Layer.weight n m L w * Layer.legs n (w ∘ Column.Layer.bind m L) a *
      Layer.legs n w u * Layer.legs n w v
  let g (w : (strip m L).SpinTable n) : ℝ :=
    (strip m L).weight n w *
      Layer.openLegs n ((strip m L).bind 1) ((strip m L).bind 0) w (stripMarkEquiv n m L a) *
      Layer.legs n w (stripTableEquiv n m L u) * Layer.legs n w (stripTableEquiv n m L v)
  calc
    _ = ∑ w, f w := by
      simp only [Column.Layer.layer,Layer.layer,_root_.Matrix.of_apply]
      exact Finset.sum_congr (by ext; simp only [Finset.mem_univ]) (fun _ _ => rfl)
    _ = ∑ w, g w := by
      refine Fintype.sum_equiv (stripTableEquiv n m L) f g fun w => ?_
      unfold f g
      rw [strip_weight,strip_mark_legs,strip_legs,strip_legs]
    _ = _ := by
      simp only [_root_.Matrix.submatrix_apply,Double.layer,Layer.layer,_root_.Matrix.of_apply]
      exact Finset.sum_congr (by ext; simp only [Finset.mem_univ]) (fun _ _ => rfl)

theorem strip_reflected (n : ℕ) (m L : ℕ+) :
    reflected (Column.Layer.layer n m L) =
      _root_.Matrix.reindex ((stripTableEquiv n m L).prodCongr (stripTableEquiv n m L)).symm
        ((stripTableEquiv n m L).prodCongr (stripTableEquiv n m L)).symm
        (reflected ((strip m L).layer n)) := by
  ext ⟨u,v⟩ ⟨x,y⟩
  simp only [reflected,_root_.Matrix.reindex_apply,_root_.Matrix.submatrix_apply,
    Equiv.symm_symm,Equiv.prodCongr_apply,_root_.Matrix.sum_apply,_root_.Matrix.kronecker_apply]
  refine Fintype.sum_equiv (stripMarkEquiv n m L) _ _ fun a => ?_
  rw [strip_layer]
  rfl

theorem column_norm (n : ℕ) (m L : ℕ+) :
    ‖reflected (Column.Layer.layer n m L)‖ = ‖Flat.layer n (2*m) L‖ := by
  rw [strip_reflected,Layer.norm_reindex,strip_norm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
