module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Observation

/-! Compare two selected coordinates of a common complex
family by means of their real slices. All coordinates are
required to tend to zero for the uniform input neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n k j : ℕ} {P : ℕ → Set E} {Q : ℕ → Set F} {f g : ℝ → E}
open Acceleration.Bundle (Sheet get repeatAlong)
open Acceleration.Scalar (Hull embed extend)
variable {ι : Type} {a b : ι} {U : AddSubgroup (E × E)} {V : AddSubgroup (F × F)}
    {x y : ℂ → Hull (Sheet ι E)}


def axisAt (a b : ι) (u v : ℝ → Sheet ι E) (t : ℝ) := (u t a,v t b)

def link (a b : ι) (U : AddSubgroup (E × E)) :
    AddSubgroup ((ℂ → Hull (Sheet ι E)) × (ℂ → Hull (Sheet ι E))) where
  carrier := {p | ∃ u v : ℝ → Sheet ι E, (∀ t : ℝ, p.1 t = embed _ (u t)) ∧
    (∀ t : ℝ, p.2 t = embed _ (v t)) ∧ Tendsto u (𝓝 0) (𝓝 0) ∧
      Tendsto v (𝓝 0) (𝓝 0) ∧ ∀ᶠ t in 𝓝 (0:ℝ), axisAt a b u v t ∈ U}
  zero_mem' := by
    refine ⟨0,0,fun _ => (map_zero _).symm,fun _ => (map_zero _).symm,
      tendsto_const_nhds,tendsto_const_nhds,?_⟩
    exact .of_forall fun _ => U.zero_mem
  add_mem' := by
    rintro x y ⟨u,v,hx,hy,hu,hv,h⟩ ⟨u',v',hx',hy',hu',hv',h'⟩
    refine ⟨u+u',v+v',fun t => ?_,fun t => ?_,?_,?_,(h.and h').mono fun _ hz => U.add_mem hz.1 hz.2⟩
    · change x.1 t + y.1 t = embed _ (u t + u' t)
      rw [map_add,hx,hx']
    · change x.2 t + y.2 t = embed _ (v t + v' t)
      rw [map_add,hy,hy']
    · simpa only [Pi.add_def,add_zero] using hu.add hu'
    simpa only [Pi.add_def,add_zero] using hv.add hv'
  neg_mem' := by
    rintro x ⟨u,v,hx,hy,hu,hv,h⟩
    refine ⟨-u,-v,fun t => ?_,fun t => ?_,?_,?_,h.mono fun _ hz => U.neg_mem hz⟩
    · change -x.1 t = embed _ (-u t)
      rw [map_neg,hx]
    · change -x.2 t = embed _ (-v t)
      rw [map_neg,hy]
    · simpa only [Pi.neg_def,neg_zero] using hu.neg
    simpa only [Pi.neg_def,neg_zero] using hv.neg

theorem link_mono {W : AddSubgroup (E × E)} (h : U ≤ W) :
    link a b U ≤ link a b W := by
  rintro x ⟨u,v,hx,hy,hu,hv,he⟩
  exact ⟨u,v,hx,hy,hu,hv,he.mono fun _ hz => h hz⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
