module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Sensor

/-! Place the spin readers on one finite set of raw coordinates. Any fixed
extension of a finite pattern gives the same recorded law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {z : Site} {P : Sensor B 0 ℓ}

open Stress.Fixed.Construction.Mesh.Root.Block (tile)
open Joining.Shield.Layer (Pixel)

structure Readers (R : Layout m) (B : Type) [Fintype B] where
  pins : Pins R
  inside : ∀ p, pins p ⊆ R.region
  disjoint : pins.Separated
  law : Pixel R → SpinConfiguration 2 → Law B
  measurable : ∀ p b, Measurable fun σ => (law p σ).mass b
  support : ∀ p σ τ, (∀ i ∈ pins p, σ i = τ i) → law p σ = law p τ

namespace Readers

variable (a : Readers R B) (σ₀ : SpinConfiguration 2)
    (K : ℕ → Site → Word B m → Law B)

def rows : Rows R B where
  sensor z d η := a.law (z,d) (fillRegion R.region σ₀ η)
  measurable z d b := (a.measurable (z,d) b).comp (continuous_fill _ _).measurable
  rule := K

omit [Nonempty B] in
theorem reads : a.pins.Reads (a.rows σ₀ K) := by
  intro z d η ξ he
  refine a.support (z,d) _ _ fun i hi => ?_
  simp only [fillRegion,dite_eq_left (a.inside _ hi)]
  exact he ⟨i,_⟩ hi

omit [Nonempty B] in
theorem exact_read (z : ↥R.leaf) (d : ↥(box m)) (σ : SpinConfiguration 2) :
    (a.rows σ₀ K).sensor z d (read R.region σ) = a.law (z,d) σ := by
  refine a.support (z,d) _ _ fun i hi => ?_
  rw [fillRegion,dite_eq_left (a.inside _ hi)]
  rfl

omit [Nonempty B] in
theorem boundary (τ₀ : SpinConfiguration 2) : a.rows σ₀ K = a.rows τ₀ K := by
  have h : (a.rows σ₀ K).sensor = (a.rows τ₀ K).sensor := by
    funext z d η
    refine a.support (z,d) _ _ fun i hi => ?_
    simp only [fillRegion,dite_eq_left (a.inside _ hi)]
  have eq : ∀ (a b : Rows R B), a.sensor = b.sensor → a.rule = b.rule → a = b := by
    rintro ⟨u,_,x⟩ ⟨v,_,y⟩ hu hx
    change u = v at hu
    change x = y at hx
    subst v y
    rfl
  exact eq _ _ h rfl

def Agrees (a : Readers R B) (P : Sensor B 0 ℓ) (z : Site) :=
  ∀ hz : z ∈ R.leaf, ∀ d : ↥(box m),
    tile 0 ℓ (child m z d) ⊆ a.pins (⟨z,hz⟩,d) ∧
    ∀ σ, a.law (⟨z,hz⟩,d) σ = P.read σ (child m z d)

omit [Nonempty B] in
theorem placed (h : a.Agrees P z) : Rows.BaseCell (a.rows σ₀ K) a.pins P z :=
  fun hz d => ⟨(h hz d).1,fun σ => (a.exact_read σ₀ K _ _ σ).trans ((h hz d).2 σ)⟩

end Readers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
