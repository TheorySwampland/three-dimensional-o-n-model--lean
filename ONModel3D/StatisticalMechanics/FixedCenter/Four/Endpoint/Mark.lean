module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Single
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Result

/-! The full product tilt acts only in the first plane, at the source
endpoint of each oriented edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

variable {N : ℕ+} {V E : Type} [Fintype E] (G : Graph N V E) (u : E → ℝ)

def sceneBoost (z : Scene N V E) := mark G u z.1 z.2

def bias (i : Branch E) := if i.2 then Chain.shift u i.1 else 0

def vertex (r : Base N V E) (i : Branch E) := G.A r.1 (Leaf.corner G.u G.v i.1) i.2

def center (r : Base N V E) (i : Branch E) := r.2 (i.1.1,i.2)

omit [Fintype E] in
theorem drift_eq (r : Base N V E) (i : Branch E) :
    G.drift r i = vertex G r i * conj (center r i) := rfl

theorem mark_eq (r : Base N V E) (Y : Branch E → ℂ) :
    mark G u r Y = ∏ i : Branch E, q (bias u i) (vertex G r i) (center r i) (Y i) := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, bias, ite_true, Bool.false_eq_true, ite_false, q_zero, mul_one]
  rfl

theorem mark_edges (r : Base N V E) (Y : Branch E → ℂ) :
    mark G u r Y = ∏ e, q (u e) (G.A r.1 (G.u e) true) (r.2 (e,true)) (Y ((e,true),true)) := by
  rw [mark_eq, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, bias, Chain.shift, vertex, center, Leaf.corner, ite_true,
    Bool.false_eq_true, ite_false, q_zero, mul_one]

theorem continuous_sceneBoost : Continuous (sceneBoost G u) := by
  unfold sceneBoost
  simp only [mark_edges]
  refine continuous_finsetProd _ fun e _ => ?_
  have ha : Continuous (fun z : Scene N V E => G.A z.1.1 (G.u e) true) :=
    (G.continuous_A _ _).comp continuous_fst.fst
  unfold q Normal.dot
  fun_prop

theorem continuous_mark : Continuous (Function.uncurry (mark G u)) := continuous_sceneBoost G u

theorem continuous_boost (m : ℕ) (t : E → ℝ) : Continuous (G.boost (m := m) t) := by
  have hc : Continuous (fun z : Path N V E m =>
      (z.1, fun i => Polar.last (z.2 i))) :=
    continuous_fst.prodMk (continuous_pi fun i =>
      Polar.continuous_last.comp ((continuous_apply i).comp continuous_snd))
  exact (continuous_sceneBoost G t).comp hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
