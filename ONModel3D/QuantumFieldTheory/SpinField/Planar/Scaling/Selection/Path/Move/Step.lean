module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Test
import Mathlib.Tactic.Abel

/-! A time step tested at an auxiliary scale. Both the displacement
and the test point may come from a further reindexing. The relative
size of this scale and the speed is otherwise unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {u : Family ι X X}
    {w : κ → ℝ} {y : ℕ → κ → X} {t : κ → ι}

open Secant

theorem step_values [CompleteSpace E]
    (h : Step l a p u q) (hp : BoundedCoeff l p) (hu : BoundedCoeff l u)
    (h₀ : (fun i => origin (u i)) =O[l] a) (ha : PositiveScale l a)
    (ht : Tendsto t b l) (hw : Tendsto w b (𝓝 0)) (hc : (a ∘ t) =O[b] w)
    (hy : ∀ᶠ m in atTop, y m =O[b] w) :
    Agree b w (values (p ∘ t) y + values (q ∘ t) y)
      (values (p ∘ t) (y + values (u ∘ t) y)) := by
  have hn := ha.pos.mono fun _ hi => hi.le
  have he := ((factor_iff_close hn).mp (h.factor hp hu h₀ ha.zero ha.pos)).2
  have hb := bounded_reindex hp ht
  have hv := values_bound (bounded_reindex hu ht) hw ((h₀.comp_tendsto ht).trans hc) hy
  intro N
  filter_upwards [hy, hv, eventually_ge_atTop N] with m hm hv' hN
  let z := y m + jet (u ∘ t) m (y m)
  have hz : z =O[b] w := hm.add hv'
  have hs := hm.trans_tendsto hw
  have h₁ := (he.evaluate ht hs m N).trans (hc.pow N)
  have hr : error (y m) (a ∘ t) m N =O[b] fun i => w i ^ N :=
    (power hm hw (Nat.le_succ_of_le hN)).add (hc.pow N)
  obtain ⟨n, hn', hd⟩ := ((eventually_ge_atTop m).and
    (Secant.evaluate hp hu h₀ ha.zero hn ht hs m N)).exists
  have h₂ := hd.trans hr
  have h₃ := lower hb hz hw (Nat.le_succ_of_le hn') (Nat.le_succ_of_le hN)
  have h₄ := lower hb hm hw (Nat.le_succ_of_le hn') (Nat.le_succ_of_le hN)
  refine (((h₁.add h₂).add h₃).sub h₄).congr_left fun i => ?_
  let r := Series.apply (slope p u a) u
  change jet (q ∘ t) m (y m) i - jet (r ∘ t) m (y m) i +
      (jet (r ∘ t) m (y m) i - (jet (p ∘ t) (n+1) z i - jet (p ∘ t) (n+1) (y m) i)) +
      (jet (p ∘ t) (n+1) z i - jet (p ∘ t) m z i) -
      (jet (p ∘ t) (n+1) (y m) i - jet (p ∘ t) m (y m) i) =
    jet (p ∘ t) m (y m) i + jet (q ∘ t) m (y m) i - jet (p ∘ t) m z i
  abel

theorem close_values (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (ha : PositiveScale l a)
    (he : ∀ y : ι × X → X, y =O[l ×ˢ ⊤] (a ∘ Prod.fst) →
      Agree (l ×ˢ ⊤) (a ∘ Prod.fst)
        (values (p ∘ Prod.fst) (fun _ => y)) (values (q ∘ Prod.fst) (fun _ => y))) :
    Close l a p q := by
  have hh : Secant.Represents l a p (rebase q (fun _ => 0)) := by
    refine Translates.of_evaluation hq hp ha tendsto_const_nhds ?_
    intro y hy N
    simpa only [zero_add, values, Function.comp_apply] using he y hy N
  have hh' : Secant.Represents l a q (rebase q (fun _ => 0)) := by
    refine Translates.of_evaluation hq hq ha tendsto_const_nhds ?_
    intro y hy N
    simp only [zero_add, sub_self]
    exact Eventually.of_forall fun _ => isBigO_zero _ _
  exact hh.close hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
