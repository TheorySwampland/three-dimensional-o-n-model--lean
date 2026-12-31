module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Convergence
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Pairing

/-! Pair the translated insertion with the distant magnetic leg. The
physical offset can be rounded, but the two signs must use opposite
offsets about the same centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter
open scoped Topology

def residual (M : Pair) (F : Triple) (x z v : Point) (r a c : ℝ) : ℝ :=
  (F (x + v) x z - F (x - v) x z) / (2 * r * a) -
    c * ((M (x + v) z - M (x - v) z) / (2 * r))

variable {M : ℕ → Pair} {F : ℕ → Triple} {m : Pair} {f : Triple}
  {x z e : Point} {u w : ℕ → Point} {v : ℕ → ℕ → Point}
  {r : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {c : ℝ}

/-- The same conclusion holds with moving centres and arbitrary offsets
converging at each fixed separation. In particular, no bound on the
rounding error divided by the separation is required. -/
theorem Paired.of_residual (hm : PairLimit M m) (hf : TripleLimit F f)
    (hxz : x ≠ z) (he : e ≠ 0) (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 z))
    (hv : ∀ᶠ j in atTop, Tendsto (v j) atTop (𝓝 (r j • e)))
    (hb : Tendsto (fun p : ℕ × ℕ =>
      residual (M p.2) (F p.2) (u p.2) (w p.2) (v p.1 p.2) (r p.1) (a p.1 p.2) c)
      (atTop.curry atTop) (𝓝 0)) :
    Paired m f x z e r a c := by
  refine ⟨fun j i => F i (u i + v j i) (u i) (w i) - F i (u i - v j i) (u i) (w i),
    fun j i => M i (u i + v j i) (w i) - M i (u i - v j i) (w i), ?_, hb⟩
  have hs : Tendsto (fun j => r j • e) atTop (𝓝 0) := by simpa using ht.smul_const e
  have hp : Tendsto (fun j => x + r j • e) atTop (𝓝 x) := by simpa using hs.const_add x
  have hn : Tendsto (fun j => x - r j • e) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub hs
  filter_upwards [hv,hp.eventually_ne hxz,hn.eventually_ne hxz] with j hj h₁ h₂
  have hne := smul_ne_zero (hr j).ne' he
  have ha : x + r j • e ≠ x := add_ne_left.mpr hne
  have hb : x - r j • e ≠ x := by
    rw [sub_eq_add_neg, add_ne_left]
    exact neg_ne_zero.mpr hne
  have hw' := hu.prodMk_nhds hw
  exact ⟨((hf _ _ _ hxz ha h₁).comp
      (tendsto_id.prodMk ((hu.add hj).prodMk_nhds hw'))).sub
        ((hf _ _ _ hxz hb h₂).comp (tendsto_id.prodMk ((hu.sub hj).prodMk_nhds hw'))),
    ((hm _ _ h₁).comp (tendsto_id.prodMk ((hu.add hj).prodMk_nhds hw))).sub
      ((hm _ _ h₂).comp (tendsto_id.prodMk ((hu.sub hj).prodMk_nhds hw)))⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
