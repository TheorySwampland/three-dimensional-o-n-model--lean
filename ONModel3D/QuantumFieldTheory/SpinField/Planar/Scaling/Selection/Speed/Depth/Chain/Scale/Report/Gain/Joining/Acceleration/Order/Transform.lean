module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Link

/-! The real inputs of an array operation control its
restriction to the common axis in the complex family. -/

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


theorem link_linear (A : E →L[ℝ] F)
    (hA : ∀ y ∈ U, (A y.1,A y.2) ∈ V)
    (h : (x,y) ∈ link a b U) :
    ((fun t => Scalar.extend (repeatAlong id A) (x t)),
      (fun t => Scalar.extend (repeatAlong id A) (y t))) ∈ link a b V := by
  obtain ⟨u,v,hu,hv,ht,hs,he⟩ := h
  dsimp only at hu hv
  let D : Sheet ι E →L[ℝ] Sheet ι F := repeatAlong id A
  have hd : Tendsto D (𝓝 0) (𝓝 0) := by simpa only [map_zero] using D.continuous.tendsto 0
  refine ⟨D ∘ u,D ∘ v,fun t => ?_,fun t => ?_,hd.comp ht,hd.comp hs,?_⟩
  · change Scalar.extend D (x t) = _
    simp only [hu,Scalar.extend_embed,Function.comp_apply]
  · change Scalar.extend D (y t) = _
    simp only [hv,Scalar.extend_embed,Function.comp_apply]
  exact he.mono fun t hz => hA _ hz

variable [CompleteSpace F] {f : ι → ℝ → E → F}
    {g : ℂ → Hull (Sheet ι E) → Hull (Sheet ι F)}

theorem link_analytic (p : Scalar.Cover f) (h₀ : ∀ i, f i 0 0 = 0)
    (hf : Scalar.Form (Scalar.parallel f) g)
    (hl : ∀ᶠ w : ℝ × E × E in 𝓝 0, w.2 ∈ U → (f a w.1 w.2.1,f b w.1 w.2.2) ∈ V)
    (h : (x,y) ∈ link a b U) :
    ((fun t => g t (x t)),fun t => g t (y t)) ∈ link a b V := by
  obtain ⟨u,v,hu,hv,ht,hs,he⟩ := h
  dsimp only at hu hv
  have h₁ : Tendsto (fun t => (t,u t)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds ht
  have h₂ : Tendsto (fun t => (t,v t)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds hs
  have hd : Tendsto (Function.uncurry (Scalar.parallel f)) (𝓝 0) (𝓝 0) := by
    have hz : Function.uncurry (Scalar.parallel f) 0 = 0 := Scalar.parallel_zero f h₀
    simpa only [hz] using p.expansion.analyticAt.continuousAt.tendsto
  refine ⟨fun t => Scalar.parallel f t (u t),fun t => Scalar.parallel f t (v t),
    fun t => ?_,fun t => ?_,hd.comp h₁,hd.comp h₂,?_⟩
  · change g t (x t) = _
    rw [hu,hf.read]
  · change g t (y t) = _
    rw [hv,hf.read]
  have h₃ : Tendsto (axisAt a b u v) (𝓝 0) (𝓝 0) := by
    have h₄ (i : ι) : Tendsto (get (fun _ : ι => E) i) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (get (fun _ : ι => E) i).continuous.tendsto 0
    exact ((h₄ a).comp ht).prodMk_nhds ((h₄ b).comp hs)
  have h₅ : Tendsto (fun t => (t,axisAt a b u v t)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds h₃
  filter_upwards [h₁.eventually p.represents,h₂.eventually p.represents,h₅.eventually hl,he]
    with t hv₁ hv₂ hh he
  unfold axisAt
  rw [hv₁.2 a,hv₂.2 b]
  exact hh he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
