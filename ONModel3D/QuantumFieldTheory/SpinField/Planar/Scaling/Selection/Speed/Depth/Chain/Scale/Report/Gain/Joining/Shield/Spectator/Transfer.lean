module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Guard
import Mathlib.Topology.Instances.Matrix

/-! Limits of guarded finite programs only use the raw and inverse coordinates actually present in the drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Cut
open Filter
open scoped Topology Classical
variable {κ : Type} {s : Network.Diagram.Shape} {x : Network.Diagram.Data s}
    {B ε : ℝ}

theorem inverse_limit [Fintype κ] [DecidableEq κ] {M I : Matrix κ κ ℝ}
    {m r : ℕ → Matrix κ κ ℝ}
    (h : M * I = 1) (he : ∀ᶠ n in atTop, m n * r n = 1)
    (ht : ∀ k l, Tendsto (fun n => m n k l) atTop (𝓝 (M k l))) (k l : κ) :
    Tendsto (fun n => r n k l) atTop (𝓝 (I k l)) := by
  have h₁ : Tendsto m atTop (𝓝 M) := tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => ht i j
  have hd : M.det ≠ 0 := by
    have hu := congrArg Matrix.det h
    rw [Matrix.det_mul,Matrix.det_one] at hu
    exact left_ne_zero_of_mul_eq_one hu
  have hc := continuousAt_matrix_inv M (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hd)
  have hr : Tendsto r atTop (𝓝 I) := by
    rw [← Matrix.inv_eq_right_inv h]
    exact (hc.tendsto.comp h₁).congr' (he.mono fun _ h' => Matrix.inv_eq_right_inv h')
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hr k) l

theorem program_limit (P : Program (Atom s) (Key s κ)) {f : Atom s → Prop}
    (hg : Geometry.Guard B ε x P f)
    {g : Slot (Atom s) (Key s κ) → ℝ} {u : ℕ → Slot (Atom s) (Key s κ) → ℝ}
    (hu : ∀ z, Geometry.Good B ε x z → Tendsto (fun n => u n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => P.finish (RingHom.id ℝ) (u n)) atTop
      (𝓝 (P.finish (algebraMap ℝ ℝ) g)) := by
  have hm (w : Multiset (Slot (Atom s) (Key s κ))) (hw : ∀ z ∈ w, Geometry.Good B ε x z) :
      Tendsto (fun n => (w.map (u n)).prod) atTop (𝓝 (w.map g).prod) := by
    induction w using Multiset.induction_on with
    | empty => simp only [Multiset.map_zero,Multiset.prod_zero]; exact tendsto_const_nhds
    | cons z w ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons]
      exact (hu _ (hw _ (Multiset.mem_cons_self _ _))).mul
        (ih fun v hv => hw v (Multiset.mem_cons_of_mem hv))
  unfold Program.finish
  exact tendsto_finsetSum _ fun i _ =>
    ((hu (.inl _) (hg.free i)).const_mul (P.weight i)).mul (hm _ (hg.done i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
