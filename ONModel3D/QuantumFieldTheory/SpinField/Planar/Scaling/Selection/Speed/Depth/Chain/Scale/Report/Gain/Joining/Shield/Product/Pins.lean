module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Rare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Sample

/-! A raw wall only reveals its pinned angles and its finite private
record. Agreement on those entries controls the fitted posterior
even on zero-mass histories. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open StatisticalMechanics NonGaussian Stress.Fixed.Construction
open LayerBridge.Exterior (read)
open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Raw (Probe Evidence)
open Real (exp)

variable {T I : Type} {A : I → Type} {L : Layout T} {r₀ : ℕ}
    {Λ : Finset Site} {u : Region L I r₀} {e : T}
    {D : Evidence ((i : I) → A i)}

structure Region.Sees (u : Region L I r₀) (e : T) (D : Evidence ((i : I) → A i)) : Prop where
  raw : ∀ i ∈ D.pins, i - u.x e ∈ box (u.radius e)
  atom : ∀ w z, (∀ i ∈ u.marks e, w i = z i) → D.code w z

theorem Region.Sees.reading (h : u.Sees e D) {f : Pattern 2 Λ × ((i : I) → A i) → ℝ}
    (hf : ∀ x y, D.same x y → f x = f y) :
    u.Uses (read Λ) e f := by
  constructor
  · intro w σ τ he
    refine hf _ _ ⟨?_,D.equiv.refl _⟩
    intro i hi
    change σ (-u.x e + i.val) = τ (-u.x e + i.val)
    rw [neg_add_eq_sub]
    exact he _ (h.raw i.val hi)
  intro b w z hw
  exact hf _ _ ⟨fun _ _ => rfl,h.atom w z hw⟩

variable [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 Λ × ((i : I) → A i)) (Pattern 2 Λ × ((i : I) → A i))]
    {K : Ordered I A (Pattern 2 Λ)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {P : T → Probe Λ ((i : I) → A i)} {θ ε H z a : ℝ} {C : T → Finset (Finset T)}
    {μ : Measure (Pattern 2 Λ × ((i : I) → A i))}

theorem Region.Fits.raw (h : u.Fits (read Λ) K)
    (hν : IsFreeBoundaryState betaChi ν)
    (hk : ∀ i w, Measurable fun η => (K.kernel i η w).mass (w i))
    (hp : Price ν r₀ H z) (hz : 4*a ≤ z) (he : ε ≤ exp (-H))
    (hw : ∀ i, L.pivot ≤ L.level i → u.Sees i (P i).wall)
    (hf : ∀ i, L.pivot ≤ L.level i → L.level i ≤ L.last → u.Sees i (P i).fixed)
    (hj : ∀ i, L.pivot ≤ L.level i →
      (∫ x, (P i).hit θ x ∂Raw.trial ν K.law) ≤ exp (-H)) :
    Deep (Raw.survey P θ C) L μ (Raw.trial ν K.law) ε (exp (-a)) := by
  refine h.deep hν (Raw.sample hν hk).1 hp hz he (fun i hi => ?_) (fun i hi hj f hu =>
    (hf i hi hj).reading hu)
  exact ⟨(P i).bounded_hit θ,(hw i hi).reading (fun _ _ => (P i).hit_eq θ),hj _ hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
