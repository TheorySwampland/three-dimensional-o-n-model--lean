module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Truncation

/-! Descend from an arbitrary source order to a prescribed one. The
unused source coefficients cost only a power of the displacement,
even when the two measurements are taken at quite different speeds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {w : ι → ℝ}

theorem Translates.of_scale (h : Translates l a x p q) (hw : a =O[l] w) :
    Translates l w x p q := by
  intro k N
  filter_upwards [(show Secant.Represents l a q (rebase p x) from h) k N] with m hm
  exact hm.trans (((hw.pow N).comp_tendsto tendsto_fst).mul
    (isBigO_refl (fun z : ι × X => ‖z.2‖ ^ k) _))

theorem Translates.estimate (h : Translates l a x p q) (hp : BoundedCoeff l p)
    (hs : Small l x w) (ha : a =O[l] scale x w 1) {i k : ℕ} (hi : i ≤ k) (N : ℕ) :
    (fun z : ι × X => q z.1 i (fun _ => z.2) -
      ((p z.1).changeOriginSeries i).partialSum (k+1-i) (x z.1) (fun _ => z.2))
      =O[l ×ˢ ⊤] fun z => (‖x z.1‖ ^ (k+1-i) + w z.1 ^ N) * ‖z.2‖ ^ i := by
  let M := k+1+N
  have hh : Secant.Represents l (scale x w 1) q (rebase p x) := h.of_scale ha
  obtain ⟨m, hm, he⟩ := ((eventually_ge_atTop k).and (hh i M)).exists
  have hu := Secant.large_power (m := k-i) (N := N) (j := M) hs
    (by unfold M; omega) (by unfold M; omega)
  have hr := rebase_error hp hs.displacement hi hm
  rw [show k+1-i = k-i+1 by omega] at hr
  have ht := hr.trans (hs.power (k-i) N)
  have hl : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have hv := isBigO_refl (fun z : ι × X => ‖z.2‖ ^ i) (l ×ˢ ⊤)
  have h₁ := he.trans ((hu.comp_tendsto hl).mul hv)
  have h₂ := (IsBigO.of_norm_le
    (term_bound ((rebase p x m - rebase p x k) ∘ Prod.fst) i Prod.snd)).trans
      ((ht.norm_left.comp_tendsto hl).mul hv)
  refine (h₁.add h₂).congr (fun z => ?_) (fun z => ?_)
  · simp only [term, Function.comp_apply, Pi.sub_apply, FormalMultilinearSeries.sub_apply,
      _root_.sub_apply, sub_add_sub_cancel, rebase]
  · simp only [Function.comp_apply, error, show k+1-i = k-i+1 by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
