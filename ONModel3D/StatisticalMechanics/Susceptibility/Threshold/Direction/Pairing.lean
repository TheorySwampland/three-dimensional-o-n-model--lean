module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Interface
public import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Passage from paired lattice estimates to the two directional limits.
The lattice index tends to infinity first. For each fixed separation the
unscaled odd differences can carry arbitrary rounding errors tending to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter
open scoped Topology

variable {m l : Pair} {f h : Triple} {x z e : Point}
  {r A : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {c : ℝ}

/-- The paired odd differences at radius `r j`, with lattice index `i`.
`a j i` is the normalization of the insertion before passing to the limit.
The residual is measured after rescaling by the inverse separation. -/
def Paired (m : Pair) (f : Triple) (x z e : Point) (r : ℕ → ℝ)
    (a : ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ F M : ℕ → ℕ → ℝ,
    (∀ᶠ j in atTop,
      Tendsto (F j) atTop (𝓝 (f (x + r j • e) x z - f (x - r j • e) x z)) ∧
      Tendsto (M j) atTop (𝓝 (m (x + r j • e) z - m (x - r j • e) z))) ∧
    Tendsto (fun p : ℕ × ℕ => F p.1 p.2 / (2 * r p.1 * a p.1 p.2) -
      c * (M p.1 p.2 / (2 * r p.1))) (atTop.curry atTop) (𝓝 0)

private theorem outer_zero {E : ℕ × ℕ → ℝ} {g : ℕ → ℝ}
    (hi : ∀ᶠ j in atTop, Tendsto (fun i => E (j,i)) atTop (𝓝 (g j)))
    (he : Tendsto E (atTop.curry atTop) (𝓝 0)) : Tendsto g atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hi,eventually_curry_iff.mp (Metric.tendsto_nhds.mp he _ (half_pos hε))]
    with j hj h
  exact lt_of_le_of_lt (le_of_tendsto (hj.dist tendsto_const_nhds)
    (h.mono fun _ hk => hk.le)) (half_lt_self hε)

private theorem central {g : Point → ℝ} (hg : DifferentiableAt ℝ g x)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j => (g (x + r j • e) - g (x - r j • e)) / (2 * r j))
      atTop (𝓝 (fderiv ℝ g x e)) := by
  have ht' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hr⟩
  have hp := (hg.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right.comp ht'
  have hn := (hg.hasFDerivAt.hasLineDerivAt (-e)).tendsto_slope_zero_right.comp ht'
  have hh := (hp.sub hn).div_const 2
  rw [map_neg, sub_neg_eq_add, add_self_div_two] at hh
  refine hh.congr fun j => ?_
  simp only [Function.comp_apply, smul_neg, ← sub_eq_add_neg, smul_eq_mul]
  ring

private theorem Paired.limit (hp : Paired m f x z e r a c)
    (hm : DifferentiableAt ℝ (fun u => m u z) x) (hr : ∀ j, 0 < r j)
    (ht : Tendsto r atTop (𝓝 0))
    (ha : ∀ᶠ j in atTop, 0 < A j ∧ Tendsto (a j) atTop (𝓝 (A j))) :
    Tendsto (fun j => difference f x z e (r j) (A j)) atTop
      (𝓝 (c * fderiv ℝ (fun u => m u z) x e)) := by
  obtain ⟨F,M,hi,he⟩ := hp
  have hzero : Tendsto (fun j => difference f x z e (r j) (A j) -
      c * ((m (x + r j • e) z - m (x - r j • e) z) / (2 * r j))) atTop (𝓝 0) := by
    refine outer_zero ?_ he
    filter_upwards [hi,ha] with j hj hA
    have hn : 2 * r j * A j ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (hr j).ne') hA.1.ne'
    exact (hj.1.div (hA.2.const_mul (2 * r j)) hn).sub
      ((hj.2.div_const (2 * r j)).const_mul c)
  simpa only [sub_add_cancel, zero_add] using
    hzero.add ((central (e := e) hm hr ht).const_mul c)

/-- Ordinary and remote pairings must use the same radii, insertion norm and
coefficient. No uniformity of fixed-radius convergence in the radius is needed. -/
theorem Slopes.of_pairings
    (hm : DifferentiableAt ℝ (fun u => m u z) x)
    (hl : DifferentiableAt ℝ (fun u => l u z) x)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0))
    (ha : ∀ᶠ j in atTop, 0 < A j ∧ Tendsto (a j) atTop (𝓝 (A j))) (hc : 0 < c)
    (hf : Paired m f x z e r a c) (hh : Paired l h x z e r a c) :
    Slopes m l f h x z e :=
  ⟨r,A,c,hr,ht,hc,hf.limit hm hr ht ha,hh.limit hl hr ht ha⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
