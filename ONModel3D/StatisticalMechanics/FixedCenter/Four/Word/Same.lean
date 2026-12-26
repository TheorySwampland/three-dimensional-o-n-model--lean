module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Family

/-! A change of the Gaussian variables at one edge leaves words supported away from it unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

variable (G : Graph N V E) (s : ℝ)
  {e : E} {x y : Snapshot N V E} (h : Outside.Same e x y)
include h

theorem same_root (i : V) (l : Bool) :
    View.phase G s x (l, .inl i) = View.phase G s y (l, .inl i) := by
  change (Normal.parts (G.A x.1.1 i l)).2 = (Normal.parts (G.A y.1.1 i l)).2
  rw [h.1]

theorem same_center {a : E} (ha : a ≠ e) (l : Bool) :
    View.phase G s x (l, .inr (.inl a)) = View.phase G s y (l, .inr (.inl a)) := by
  change (Normal.parts (x.1.2 (a,l))).2 = (Normal.parts (y.1.2 (a,l))).2
  rw [h.2.1 _ ha]

theorem same_branch {a : Leaf.Side E} (ha : a.1 ≠ e) (l : Bool) :
    View.phase G s x (l, .inr (.inr a)) = View.phase G s y (l, .inr (.inr a)) := by
  have hc := h.2.1 (a.1,l) ha
  have hz : G.Z x.1 s x.2 (a,l) = G.Z y.1 s y.2 (a,l) := by
    simp only [Graph.Z, Graph.drift, point, h.1, hc, h.2.2 ((a,l),0) ha, h.2.2 ((a,l),1) ha]
  change (Normal.parts (x.1.2 (a.1,l))).2 * (Normal.parts (G.Z x.1 s x.2 (a,l))).2 =
    (Normal.parts (y.1.2 (a.1,l))).2 * (Normal.parts (G.Z y.1 s y.2 (a,l))).2
  rw [hc, hz]

theorem same_graph (a : Link E) (ha : a.2.1.1 ≠ e) :
    graph G a (View.phase G s x) = graph G a (View.phase G s y) := by
  rcases a with ⟨l, a, _ | _⟩
  · exact congrArg₂ (· / ·) (same_branch G s h (a := a) ha l)
      (same_center G s h (a := a.1) ha l)
  · exact congrArg₂ (· / ·) (same_root G s h (Leaf.corner G.u G.v a) l)
      (same_branch G s h (a := a) ha l)

theorem same_anchor (i : V) (k : ℕ) :
    anchor i k (View.phase G s x) = anchor i k (View.phase G s y) := by
  have h₁ := congrArg₂ (· / ·) (same_root G s h i true) (same_root G s h i false)
  rw [anchor, ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.pow_apply]
  exact congrArg (· ^ k) h₁

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
