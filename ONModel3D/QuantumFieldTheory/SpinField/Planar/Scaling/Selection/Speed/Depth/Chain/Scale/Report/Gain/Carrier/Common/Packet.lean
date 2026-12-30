module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common.Model
import Mathlib.Tactic.Linarith

/-! At any prescribed small tolerance choose one harmonic alphabet
and the stationary model reached by the actual lattice rule. The
terminal width can be taken in any cofinal set of odd widths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Meet Meet.Restart Meet.Restart.Tagged
open Letter.Packet.Field
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {η : ℝ}

theorem packet (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p) (hη : 0 < η) :
    let Δ := Equator.Law.dimension p Q
    ∃ (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (_ : Nonempty A) (ρ : Group3 →* Equiv.Perm A) (c : Spacing) (ψ : RealTest)
      (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ) (e : Tag.Gain) (ξ θ τ₀ : ℝ)
      (q r : ℕ) (ε d : ℝ) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (h : Tag.Fits ν ε f R e d),
      0 < ε ∧ ε ≤ η ∧ Invariant ψ ∧ Adapted f R ρ ∧ HarmonicStart R ∧ 0 < ξ ∧ 0 < θ ∧
      0 < τ₀ ∧ τ₀ ≤ θ/2 ∧ (joint hν S p Q c).NeBot ∧
      ∀ τ ∈ Set.Ioc (0:ℝ) τ₀, ∃ δ > (0:ℝ), ∃ t ∈ Set.Ioc (0:ℝ) 1,
      ∃ (n : ℕ) (g : ↥(box n) → RealTest), Arranged g ∧
        Nearby.separates hν S p Q ψ e ξ (min τ (δ/2)) ∧
        ∀ᶠ m : ℕ in atTop, Prepared hν hS p Q Δ c h hψ.interior ξ θ τ δ t g m ∧
          ∃ v : Model Q Δ m (A × Tag.Bits), Witness hν S p c h ψ ξ τ g t ρ v ∧
            Low.Inner v ∧ Low.Outer v ∧ ∃ b, Nonempty (Low.Setup v b) := by
  intro Δ
  have s := Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ
  obtain ⟨η₀,hη₀,hmodel⟩ := model hν hS hp hQ s
  have hε := lt_min hη hη₀
  obtain ⟨c,q,r,A,fa,ma,sa,na,f,R,e,d,h,ρ,ha,hR,hc,ψ,hψ,hi⟩ := initial hν hS hp hQ hε
  obtain ⟨B,hB,hchoice⟩ := choose hν hS hp hQ s.covariance hc h hψ hi
  obtain ⟨ξ,τ',hξ,hξ',hτ',hres,hsep⟩ := Nearby.parameters hν hS hp hw hQ hc hψ e hB
  obtain ⟨θ,hθ,ht⟩ := hchoice ξ ⟨hξ,hξ'⟩
  refine ⟨A,fa,ma,sa,na,ρ,c,ψ,hψ,e,ξ,θ,min τ' (θ/2),q,r,_,d,f,R,h,
    hε,min_le_left _ _,hi,ha,hR,hξ,hθ,lt_min hτ' (half_pos hθ),min_le_right _ _,hc,
    fun τ hτ => ?_⟩
  obtain ⟨δ,hδ,t,ht',n,g,hg,hprep⟩ := ht τ hτ.1
  have ht₀ : τ ≤ τ' := hτ.2.trans (min_le_left _ _)
  refine ⟨δ,hδ,t,ht',n,g,hg,hsep _ ((min_le_left _ _).trans ht₀),?_⟩
  have hΔ := (Tagged.dimension hν hS hp hQ s.covariance).2
  have hv := Omit.influence h ψ ξ g ht'.1 ht'.2 (by linarith only [hΔ] : Δ < 3/2) (16*8^3)
  filter_upwards [hprep,hv] with m hu hsmall
  obtain ⟨v,hw⟩ := hmodel hc (min_le_right _ _) ha hi hg hδ hu hsmall
  obtain ⟨hi',he'⟩ := hres v (fun j => (hw.marked j).trans ht₀)
  exact ⟨hu,v,hw,hi',he',Low.setup hν hS hp hQ hi' he'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common
