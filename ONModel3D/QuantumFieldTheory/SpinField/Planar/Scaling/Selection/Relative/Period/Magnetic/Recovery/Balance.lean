module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Error
import Mathlib.Tactic.Abel

/-! The fine-grid and local derivatives use the same empty-cell
contribution and the same response outside the children. Subtract
these before invoking the summable recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open Filter
open scoped Topology

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Cell (E I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  kernel : Submodule ℝ E
  direct : E →L[ℝ] E
  compressed : E →L[ℝ] E
  project : E →L[ℝ] E
  background : E
  outer : E
  probe : I → E →L[ℝ] ℝ
  gap : I → ℝ
  null_direct : ∀ v ∈ kernel, direct v ∈ kernel
  null_compressed : ∀ v ∈ kernel, compressed v ∈ kernel
  null_probe : ∀ i v, v ∈ kernel → probe i v = 0
  decay : Summable fun n : ℕ => ‖compressed^n‖
  replace : ∀ v, direct (project v) - compressed (project v) ∈ kernel

structure Fine (C : Cell E I) (x : ℕ → E) (a : ℝ) : Prop where
  total : Small C.kernel (fun n => x n - C.project (x n) - C.background)
  recur : Small C.kernel (fun n => x (n+1) - C.direct (x n) - C.outer)
  full : ∃ r : I → ℝ, HasSum r a ∧
    ∀ i, Tendsto (fun n => C.probe i (x n) + C.gap i) atTop (𝓝 (r i))

structure Response (C : Cell E I) (d : E) (b : ℝ) : Prop where
  total : d - C.project d - C.background ∈ C.kernel
  recur : d - C.direct d - C.outer ∈ C.kernel
  full : HasSum (fun i => C.probe i d + C.gap i) b

variable {C : Cell E I} {x : ℕ → E} {d : E} {a b : ℝ}

theorem Fine.error (h : Fine C x a) (k : Response C d b) :
    Small C.kernel (fun n => x n - d) := by
  let y (n) := C.project (x n - d)
  refine transfer (y := y) C.direct C.compressed C.decay C.null_compressed C.null_direct
    (h.recur.congr fun n => ?_) (h.total.congr fun n => ?_) (fun n => C.replace _)
  · rw [map_sub]
    convert C.kernel.neg_mem k.recur using 1
    abel
  unfold y
  rw [map_sub]
  convert C.kernel.neg_mem k.total using 1
  abel

theorem Fine.balance (h : Fine C x a) (k : Response C d b) : a = b := by
  have he := h.error k
  obtain ⟨r,hr,hp⟩ := h.full
  have hf (i) : r i = C.probe i d + C.gap i := by
    have hu := (he.limit (C.probe i) (C.null_probe i)).add_const (C.probe i d + C.gap i)
    simp only [map_sub,← add_assoc,sub_add_cancel,zero_add] at hu
    exact tendsto_nhds_unique (hp i) hu
  rw [funext hf] at hr
  exact hr.unique k.full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
