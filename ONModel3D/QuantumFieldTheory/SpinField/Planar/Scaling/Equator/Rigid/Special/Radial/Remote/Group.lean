module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Experiment

/-! The two-box reading also serves as an exterior carrier at any
larger radius at which the product has a uniform price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote

open QFTInfra.Foundation Critical Filter MeasureTheory NonGaussian
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Mobius Mobius.Table
open Selection.Threshold (Fiber)
open Equator.Rigid.Special.Radial.Forecast (Experiment)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing.Purify (constant constant_price bounded_constant)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R B A : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν}

def resize (m : Mesh ν F p Q R) (hB : 0 < B) : Mesh ν F p Q B :=
  ⟨m.spacing,(m.shift 0 B hB.le).radius,m.site,m.vanishing,m.law,
    (m.shift 0 B hB.le).scale,m.tracks⟩

theorem Samples.group (h : Samples hν m X U Λ) (hS : IsRawField F) (hp : p ≠ 0)
    (hU : (U : Filter ℕ) ≤ atTop) (hB : 0 < B) (hA : 0 ≤ A)
    (hx : Mixing.Priced ↑U (resize m hB).radius X A) :
    ∃ Y K, Input (resize m hB) Y A ∧ Carrier hν (resize m hB) Y U K Λ := by
  classical
  let l := resize m hB
  let good (k : ℕ) := IsBoundedObservable (X k) ∧ DependsOn (X k) (box (l.radius k) : Set Site) ∧
    prediction (X k) (l.radius k) ≤ A
  let Y (k : ℕ) := if good k then X k else constant 0
  have hY : Input l Y A := by
    refine ⟨.of_forall fun k => ?_,.of_forall fun k => ?_,?_⟩
    · unfold Y
      split
      · exact (show good k by assumption).1
      · exact bounded_constant _
    · unfold Y
      split
      · exact (show good k by assumption).2.1
      · exact fun _ _ _ => rfl
    filter_upwards [l.positive hB] with k hk
    unfold Y
    split
    · exact (show good k by assumption).2.2
    exact (constant_price hk 0).trans (abs_zero.trans_le hA)
  have hQ : Q ∈ clusterLaws ν F p := ⟨m.spacing,m.vanishing,m.law⟩
  obtain ⟨K,L,hL⟩ := exists_carrier hν hS hp hQ hB hA hY hU
  have he (T : Table) (hT : T ∈ Clean (beyond B)) : Λ T = L T := by
    refine h _ _ ((hL.limit T hT).congr' ?_)
    filter_upwards [hx] with k hk
    unfold sampled
    rw [show Y k = X k from ite_eq_left (show good k from hk)]
    rfl
  refine ⟨Y,K,hY,hL.size,fun T hT => ?_,?_⟩
  · rw [he T hT]
    exact hL.limit _ hT
  intro n v ρ M T ha hpr
  rw [he _ ha.member]
  exact hL.bound ha hpr

variable {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem decay (E : Experiment U P H) (h : Samples E.free E.mesh X U Λ)
    (hB : 0 < B) (hA : 0 ≤ A) (hx : Mixing.Priced ↑U (resize E.mesh hB).radius X A) :
    Flux.Decays (tensorAt Λ E.Δ E.W (Fin.elim0 : Fin 0 → Mark) 0) := by
  obtain ⟨Y,K,hY,hK⟩ := h.group E.raw E.probe E.setup.large hB hA hx
  have hview : View E.free E.F E.φ E.system E.tensor E.W E.κ E.M E.δ B Λ :=
    ⟨E.raw,E.probe,E.fixed,E.cluster,E.scales,E.dimension,hB,E.stress,E.templates,
      ⟨fun _ _ => ⟨K,hK.size,fun ha _ => hK.bound ha⟩⟩⟩
  exact hview.far_unmarked hK E.setup.large hY _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote
end
