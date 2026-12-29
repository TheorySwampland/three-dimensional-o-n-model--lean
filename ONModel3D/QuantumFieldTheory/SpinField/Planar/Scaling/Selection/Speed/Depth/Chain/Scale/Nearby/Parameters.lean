module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Resolution

/-! Fix one marker and alphabet action. The prepared law has full
inner and outer range at the base point. Throughout a smaller
visit the corresponding letters distinguish that point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Letter.Packet.Field
open Meet.Restart (approach joint)
open Recovery.Letter Recovery.Layer.Match
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Depth.Radial.Magnetic
open scoped Classical RealInnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {c : Spacing} {ψ : RealTest} {e : Tag.Gain} {B ξ τ : ℝ}

def separates (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (ψ : RealTest) (e : Tag.Gain) (ξ τ : ℝ) : Prop :=
  ∃ P : ℕ → Prop, (∀ᶠ L in approach ν S p Q, P L) ∧
    ∀ μ ∈ clusterLaws ν S p, (∀ᶠ L in approach ν S p μ, P L) →
    ∀ c : Spacing, (joint hν S p μ c).NeBot →
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {m : ℕ} (v : Model Q (dimension p Q) m (A × Tag.Bits))
      (v' : Spin.Source μ (dimension p μ) m (A × Tag.Bits)), Low.Inner v →
      Marked μ v'.W ψ e.val (ξ * (c.val / gain μ)) τ →
      v'.U.letter = v.U.letter → v'.q = v.q → μ = Q

theorem parameters (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (joint hν S p Q c).NeBot)
    (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ) (e : Tag.Gain) (hB : 0 < B) :
    ∃ ξ τ : ℝ, 0 < ξ ∧ ξ ≤ B ∧ 0 < τ ∧
      (∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        [Nonempty A] {m : ℕ} (v : Model Q (dimension p Q) m (A × Tag.Bits)),
        Marked Q v.W ψ e.val (ξ * (c.val / gain Q)) τ → Low.Inner v ∧ Low.Outer v) ∧
      ∀ τ' ≤ τ, separates hν S p Q ψ e ξ τ' := by
  have s := Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ
  obtain ⟨P,b,M,hb,_,hP,hprice⟩ := prices hν hS hp hQ hc s.positive ψ
  obtain ⟨B',hB',hres⟩ := resolution hψ e hb M
  obtain ⟨ξ,τ₀,hξ,hξ',h₀,hr⟩ := Low.resolution s hψ e (lt_min hB hB')
    (div_pos c.property s.positive)
  obtain ⟨τ₁,h₁,hs⟩ := hres ξ hξ (hξ'.trans (min_le_right _ _))
  refine ⟨ξ,min τ₀ τ₁,hξ,hξ'.trans (min_le_left _ _),lt_min h₀ h₁,
    fun v hmark => hr v (fun i => (hmark i).trans (min_le_left _ _)),?_⟩
  intro τ' hτ
  refine ⟨P,hP,?_⟩
  intro μ hμ hL c' hc' A _ _ _ _ m v v' hinner hmark hu hq
  obtain ⟨hl,hfour⟩ := hprice μ hμ hL c' hc'
  have hQ' := (Meet.Restart.Tagged.dimension hν hS hp hQ s.covariance).2
  have hμ' := (Meet.Restart.Tagged.dimension hν hS hp hμ v'.system.covariance).2
  exact (Spin.identify hν hS hp hw hQ hμ (Spin.Source.ofModel v) v' hu hq
    (base v hinner (hQ'.le.trans (by norm_num)))
    (hs v' c' (hμ'.le.trans (by norm_num)) hl hfour fun j =>
      (hmark j).trans (hτ.trans (min_le_right _ _)))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
end
