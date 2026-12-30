module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Run

/-! The screening cost is continuous at every positive table. Thus its estimates pass to any entrywise limit of physical report laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter MeasureTheory Reference
open scoped Topology Classical

variable {ι X Y A B : Type} {l : Filter ι} {S : Finset X}
    {p : X → ℝ} {q : ι → X → ℝ}

theorem mass_limit (h : ∀ x ∈ S, Tendsto (fun i => q i x) l (𝓝 (p x))) (f : X → Y) (y : Y) :
    Tendsto (fun i => mass S (q i) f y) l (𝓝 (mass S p f y)) :=
  tendsto_finsetSum _ fun x hx => h x (mem_filter.mp hx).1

theorem conditional_limit (h : ∀ x ∈ S, Tendsto (fun i => q i x) l (𝓝 (p x)))
    (hp : ∀ x ∈ S, 0 < p x) (f : X → Y) (a : X → A) (x : X) (hx : x ∈ S) (b : A) :
    Tendsto (fun i => conditional S (q i) f a (f x) b) l
      (𝓝 (conditional S p f a (f x) b)) :=
  (mass_limit h (joint f a) (f x,b)).div (mass_limit h f (f x))
    (mass_positive hp (mem_image_of_mem f hx)).ne'

theorem cost_limit [Fintype A] (h : ∀ x ∈ S, Tendsto (fun i => q i x) l (𝓝 (p x)))
    (hp : ∀ x ∈ S, 0 < p x) (f : X → Y) (a : X → A) (g : Y → B) :
    Tendsto (fun i => cost S (q i) f a g) l (𝓝 (cost S p f a g)) := by
  unfold cost
  refine tendsto_finsetSum _ fun x hx => (h x hx).mul (tendsto_finsetSum _ fun b _ => ?_)
  exact ((conditional_limit h hp f a x hx b).sub
    (conditional_limit h hp (g ∘ f) a x hx b)).abs

variable [MeasurableSpace A]

def Approaches (l : Filter ι) (v : ι → Letters A) (u : Letters A) : Prop :=
  ∀ S y, Tendsto (fun i => entries (v i) S y) l (𝓝 (entries u S y))

variable [l.NeBot]

theorem Approaches.unique {v : ι → Letters A} {u w : Letters A}
    [Fintype A] [MeasurableSingletonClass A]
    (h : Approaches l v u) (h' : Approaches l v w) : u = w :=
  entries_injective (funext fun S => funext fun y => tendsto_nhds_unique (h S y) (h' S y))

theorem realizes_limit [Fintype A] [MeasurableSingletonClass A] {v : ι → Letters A}
    {t : Reference.Table A}
    (h : ∀ S y, Tendsto (fun i => entries (v i) S y) l (𝓝 (t S y))) :
    ∃ u : Letters A, entries u = t ∧ Approaches l v u := by
  let _ : TopologicalSpace A := ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨u,hu,_⟩ := of_entry_limit h
  refine ⟨u,hu,?_⟩
  intro S y
  rw [hu]
  exact h S y

theorem Approaches.fees [Fintype A] [Fintype B] [MeasurableSpace B] [Nonempty A] [Nonempty B]
    {z : Letters (A × B)} {v : ι → Letters (A × B)} {n : ℕ} {ε : ℝ}
    (h : Approaches l v z) (hz : Strict z) (he : ∀ᶠ i in l, Fees (v i) n ε) :
    Fees z n ε := by
  intro S U i hU hi hs
  refine le_of_tendsto (cost_limit (p := entries z S) (q := fun j => entries (v j) S)
    (fun x _ => h S x) (fun x _ => hz S x) _ _ _) ?_
  exact he.mono fun j hj => hj S U i hU hi hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
