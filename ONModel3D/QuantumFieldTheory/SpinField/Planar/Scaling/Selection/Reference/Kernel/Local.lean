module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Advance

/-! Identify the nonlinear row limit from the three ordinary posterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel

open Filter Meet Meet.Green Meet.Resolvent Meet.Posterior Meet.Trajectory Meet.Coupling
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {b : Base ι E F}

variable {X S U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ι → ℕ} {m : F →L[ℝ] ℝ} {u v : F}
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {D : F →L[ℝ] X} {δ a : ι → ℝ} {ρ K : ℝ}
    {P : E →L[ℝ] X} {T : FormalMultilinearSeries ℝ E E}
    {L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    {G : Potential S U (first T) P ρ K}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))}

/-- Homogeneous local limits. The varying next-layer law is tested
only after applying a posterior coefficient of order at least two. -/
structure Local (l : Filter ι) (b : Base ι E F) (T : FormalMultilinearSeries ℝ E E)
    (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)) (u : F) : Prop where
  potential : ∀ i k w, Tendsto (fun s => b.forward s i (k+2) w) l (𝓝 (T (k+2) w))
  future : ∀ i k w, Tendsto (fun s => b.posterior s i (k+2) w (b.law s (i+1))) l
    (𝓝 (L (k+2) w u))
  signed : ∀ i k w d, Tendsto (fun s => b.posterior s i (k+1) w d) l (𝓝 (L (k+1) w d))

theorem Local.variations (h : Local l b T L u) : Compare.Variations l b :=
  ⟨fun i k w => ⟨_,h.potential i k w⟩,fun i k w => ⟨_,h.future i k w⟩,
    fun i k w d => ⟨_,h.signed i k w d⟩⟩

theorem Local.converges (h : Local l b T L u) (i : ℤ) :
    Orbit.Converges l (fun s => b.nonlinear s i) (update T L u) := by
  intro k z
  match k with
  | 0 => exact tendsto_const_nhds
  | 1 => exact tendsto_const_nhds
  | k+2 =>
    let e : Fin (k+1) ⊕ Fin 1 ≃ Fin (k+2) := finSumFinEquiv.trans (finCongr rfl)
    have ht := h.potential i k (Posterior.potential E F ∘ z)
    have hv := h.future i k (Posterior.potential E F ∘ z)
    have hd := h.signed i k (fun j => (z (e (.inl j))).1.1) (z (e (.inr 0))).2.2
    exact ht.prodMk_nhds (hv.add hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
