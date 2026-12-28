module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Direction

/-! The differential identity at the translated point. With an
arbitrary real step representative this gives equality up to every
power of the speed, before taking the quotient by the drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {u : Family ι X X} {H : Family ι X (X →L[ℝ] E)}

open Secant

theorem chain_values [CompleteSpace E] (h : Step l a p u q)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (hu : BoundedCoeff l u)
    (h₀ : (fun i => origin (u i)) =O[l] a) (ha : PositiveScale l a)
    {t : κ → ι} (ht : Tendsto t b l) {y : ℕ → κ → X}
    (hy : ∀ᶠ m in atTop, y m =O[b] (a ∘ t)) :
    Agree b (a ∘ t) (values ((derivative p + derivative q) ∘ t) y)
      (fun m i => (values (derivative p ∘ t) (y + values (u ∘ t) y) m i).comp
        (ContinuousLinearMap.id ℝ X + values (derivative u ∘ t) y m i)) := by
  have hf : Tendsto Prod.fst (b ×ˢ (⊤ : Filter X)) b := tendsto_fst
  let z := fun m => y m ∘ (Prod.fst : κ × X → κ)
  have hz : ∀ᶠ m in atTop, z m =O[b ×ˢ ⊤] (a ∘ (t ∘ Prod.fst)) :=
    hy.mono fun _ hm => hm.comp_tendsto hf
  have hh := differentiated h hp hq hu h₀ ha (ht.comp hf) hz norm_direction
  change Agree b (a ∘ t) (values (derivative p ∘ t + derivative q ∘ t) y) _
  rw [values_add]
  refine Agree.operator ?_
  exact hh

theorem shifted_chain [CompleteSpace E] (h : Step l a p u q)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (hu : BoundedCoeff l u)
    (h₀ : (fun i => origin (u i)) =O[l] a) (ha : PositiveScale l a)
    (hH : BoundedCoeff l H) (hs : Step l a (derivative p) u (H - derivative p)) :
    Close l a (derivative p + derivative q) (H ⋄ (identity ι X X + derivative u)) := by
  have hdp : BoundedCoeff l (derivative p) := bounded_deriv hp
  have hdu : BoundedCoeff l (derivative u) := bounded_deriv hu
  let K := identity ι X X + derivative u
  have hK : BoundedCoeff l K := bounded_add bounded_identity hdu
  refine close_values (bounded_add hdp (bounded_deriv hq))
    (chain_bounded hH hK) ha ?_
  intro y hy
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  let z := fun _ : ℕ => y
  have hz : ∀ᶠ m in atTop, z m =O[l ×ˢ ⊤] (a ∘ Prod.fst) :=
    Eventually.of_forall fun _ => hy
  have hc := chain_values h hp hq hu h₀ ha ht hz
  have hd := step_values hs hdp hu h₀ ha ht (ha.zero.comp ht) (isBigO_refl _ _) hz
  rw [show (H - derivative p) ∘ (Prod.fst : ι × X → ι) =
    H ∘ Prod.fst - derivative p ∘ Prod.fst from rfl, values_sub,
    add_sub_cancel] at hd
  have hk : ∀ᶠ m in atTop,
      values (K ∘ Prod.fst) z m =O[l ×ˢ ⊤] fun _ => (1:ℝ) :=
    hz.mono fun m hm => (bounded_reindex hK ht).jet_le (hm.trans_tendsto (ha.zero.comp ht)) m
  have he := hd.symm.comp hk
  have hi : values (K ∘ Prod.fst) z =
      fun m i => ContinuousLinearMap.id ℝ X + values (derivative u ∘ Prod.fst) z m i := by
    change values (identity (ι × X) X X + derivative u ∘ Prod.fst) z = _
    rw [values_add, values_identity]
    rfl
  have hh := values_chain (bounded_reindex hH ht) (bounded_reindex hK ht) (ha.zero.comp ht) hz
  rw [hi] at he hh
  exact (hc.trans he).trans hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
