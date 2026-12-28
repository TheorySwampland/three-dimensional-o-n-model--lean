module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Definition

/-! A terminal block experiment in the critical XY state.
Conditional on the spins, the letters are private. The two endpoints
can keep additional local history conditioned on the observed word.
The only error estimate required here concerns one free reference box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter

open MeasureTheory ProbabilityTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band (domain Endpoints Data)
local notation "Ω" => SpinConfiguration 2

variable {E U V A : Type} [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace V]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {μ : Measure E} {m n : ℕ}
    {x : E → U} {z : E → V} {R : E → Word A n} {δ ε : ℝ}

structure Model (ν : ProbabilityMeasure Ω) (μ : Measure E) (x : E → U) (z : E → V)
    (R : E → Word A n) (m : ℕ) (δ : ℝ) where
  origin : Site
  radius : ℕ
  sensor : Sensor A origin radius
  left : Word A n → Kernel Ω U
  right : Word A n → Kernel Ω V
  joint : Joint sensor ν μ x z R left right
  near : ∀ y, DependsOn (left y) (Block.region origin radius (box m) : Set Site)
  far : ∀ y, DependsOn (right y) (Block.region origin radius (domain n) : Set Site)ᶜ
  small : sensor.Small n (domain n) δ

theorem Model.endpoints (T : Model ν μ x z R m δ) (hν : IsFreeBoundaryState betaChi ν)
    (y : Word A n) :
    Endpoints (T.sensor.world (domain n) y) (T.sensor.posterior ν n y)
      (box m) (T.left y) (T.right y) := by
  constructor
  · intro f d hf
    exact Posterior.conditioned.gibbs _ (T.sensor.measurable_code y) 0 (free_isGibbs hν)
      (Block.region T.origin T.radius (domain n)) hf
  · intro σ τ h
    apply T.near y
    exact fun i hi => h _ (Block.mem_region.mp hi) i (Block.index_mem T.origin T.radius i)
  refine .of_forall fun σ => ?_
  filter_upwards [(T.sensor.world (domain n) y).stay (domain n) σ] with τ ht
  exact T.far y (Block.fixed_iff.mp ht)

theorem data (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {E U V A : Type} [MeasurableSpace E] [MeasurableSpace U]
      [MeasurableSpace V] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
      {μ : Measure E} [IsProbabilityMeasure μ] {m n : ℕ}
      {x : E → U} {z : E → V} {R : E → Word A n},
      Measurable x → Measurable z → Measurable R →
      (m+16 ≤ n → Nonempty (Model ν μ x z R m δ)) → Data μ x z R m n ε := by
  obtain ⟨d,hd,hp⟩ := Sensor.product hν ht hε
  refine ⟨d,hd,?_⟩
  intro E U V A _ _ _ _ _ _ _ _ _ _ μ _ m n x z R hx hz hr h hn
  obtain ⟨T⟩ := h hn
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  refine ⟨Ω,inferInstance,⟨{
    posterior := T.sensor.posterior ν n
    markov := inferInstance
    world := T.sensor.world (domain n)
    left := T.left
    right := T.right
    left_markov := T.joint.left_markov
    right_markov := T.joint.right_markov
    joint := .of_forall (T.joint.conditional hx hz hr)
    endpoints := .of_forall (T.endpoints hν)
    measurable := fun v _ => T.sensor.measurable_score n (domain n) v
    product := hp (T.joint.records hx hz hr) T.small
  }⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
end
