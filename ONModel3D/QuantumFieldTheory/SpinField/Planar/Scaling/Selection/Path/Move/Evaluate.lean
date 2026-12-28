module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Truncation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Uniform

/-! A coefficient comparison can be used at a moving argument. Even
the chosen argument may depend on the cutoff, as occurs after formally
inverting the magnetic coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {t : κ → ι} {y : ℕ → κ → X}

theorem Translates.evaluate (h : Translates l a x p q)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (ha : Tendsto a l (𝓝 0))
    (hx : Tendsto x l (𝓝 0)) (ht : Tendsto t b l)
    (hy : ∀ᶠ m in atTop, y m =O[b] (a ∘ t)) (N : ℕ) :
    ∀ᶠ m in atTop, (fun z => jet (q ∘ t) m (y m) z -
      jet (p ∘ t) m (fun i => x (t i) + y m i) z) =O[b] fun z => a (t z) ^ N := by
  have hi := (eventually_all_finset (range (N+1))).mpr fun i _ =>
    (show Secant.Represents l a q (rebase p x) from h) i N
  filter_upwards [eventually_ge_atTop N, hy, hi] with m hm hb hc
  have hz : Tendsto (y m) b (𝓝 0) := hb.trans_tendsto (ha.comp ht)
  have h₁ := lower (bounded_reindex hq ht) hb (ha.comp ht) hm (Nat.le_succ N)
  have h₂ := lower (bounded_reindex (rebase_bound hp hx m) ht) hb (ha.comp ht)
    hm (Nat.le_succ N)
  have h₃ : (fun z => jet (q ∘ t) N (y m) z - jet (rebase p x m ∘ t) N (y m) z)
      =O[b] fun z => a (t z) ^ N := by
    simp only [jet_eq_sum, ← sum_sub_distrib]
    refine IsBigO.fun_sum (A := fun i z =>
      term (q ∘ t) i (y m) z - term (rebase p x m ∘ t) i (y m) z) ?_
    exact fun i h' => Dilation.moving (p := q-rebase p x m) (hc i h') ht hz
  refine ((h₁.add h₃).sub h₂).congr_left fun z => ?_
  simp only [sub_add_sub_cancel, rebase_reindex, rebase_jet, sub_sub_sub_cancel_right,
    Function.comp_apply]

theorem Translates.origin (h : Translates l a x p q) (N : ℕ) :
    ∀ᶠ m in atTop, (fun s => Path.origin (q s) - jet p m x s) =O[l] fun s => a s ^ N := by
  filter_upwards [(show Secant.Represents l a q (rebase p x) from h) 0 N] with m hm
  have ht : Tendsto (fun s : ι => (s,(0:X))) l (l ×ˢ ⊤) :=
    tendsto_id.prodMk tendsto_top
  have hh := hm.comp_tendsto ht
  simp only [Function.comp_def, pow_zero, mul_one] at hh
  refine hh.congr_left fun s => ?_
  have hz := Secant.triangle (p s) m (x s) 0
  rw [add_zero, sum_range_succ'] at hz
  have hv (j : ℕ) : ((p s).changeOriginSeries (j+1)).partialSum (m+1-(j+1))
      (x s) (fun _ => 0) = 0 :=
    (((p s).changeOriginSeries (j+1)).partialSum _ (x s)).map_coord_zero 0 rfl
  simp only [hv, sum_const_zero, zero_add] at hz
  rw [jet, hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
