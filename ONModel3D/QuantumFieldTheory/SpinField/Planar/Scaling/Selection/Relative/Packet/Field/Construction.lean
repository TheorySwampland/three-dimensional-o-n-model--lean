module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Marked
import Mathlib.Tactic.Linarith

/-! Choose the normalized stationary model at an actual conformal
cluster. The alphabet and probe are fixed before taking a small
positive frequency. The two marker errors can then be made as
small as needed at every sufficiently large odd width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Critical MeasureTheory NonGaussian Filter Reference Stress
open Meet Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

theorem construction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : Radial.System Q Δ) :
    ∃ (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (_ : Nonempty A) (ρ : Group3 →* Equiv.Perm A)
      (c : Spacing) (ψ : RealTest) (e : Tag.Gain) (freq₀ : ℝ),
      Pack.Probe (Q.map fun ω => c.val • ω) ψ ∧ Invariant ψ ∧ 0 < freq₀ ∧
      ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ → ∀ τ : ℝ, 0 < τ →
      ∀ᶠ m : ℕ in atTop, ∃ v : Model Q Δ m (A × Tag.Bits),
        v.U.letter = bits ρ ∧ Marked Q v.W ψ e.val (freq*(c.val/gain Q)) τ := by
  obtain ⟨η,hη,hs⟩ := signal hν
  obtain ⟨_,hΔ⟩ := Meet.Restart.Tagged.dimension hν hS hp hQ s.covariance
  obtain ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,ρ,ha,_,_,hc,ψ,hψ,hi,freq₀,hf₀,hf⟩ :=
    Omit.accurate hν hS hp hQ s.covariance hη
  refine ⟨A,fa,ma,sa,na,ρ,c,ψ,e,freq₀,hψ,hi,hf₀,fun freq h₁ h₂ τ hτ => ?_⟩
  obtain ⟨δ,hδ,t,ht,ht',n,g,hg,hg',hr,hm⟩ := hf freq h₁ h₂ τ hτ
  obtain ⟨a,_,_,hu⟩ := local_reader hν hS hp hQ s.covariance hc h hψ hg'
  have hv := Omit.influence h ψ freq g ht ht' (by linarith only [hΔ] : Δ < 3/2) (16*8^3)
  let _ : TopologicalSpace (A × Tag.Bits) := ⊥
  have : DiscreteTopology (A × Tag.Bits) := ⟨rfl⟩
  have : BorelSpace (A × Tag.Bits) := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  filter_upwards [eventually_ge_atTop 1,hm,hu,hv] with m hm' hm hu hv
  have hw : 2 < (width m:ℝ) := by
    exact_mod_cast (show 2 < width m by unfold width; omega)
  obtain ⟨ho,hk,hct,hM,had,T,v,hh,_,⟨E⟩,hV,hT,U,hsite,hletter⟩ := hm
  obtain ⟨W,hW,hx⟩ := hu freq _ t had T v hh hT
  obtain ⟨he,hC⟩ := calibrated hν hS hp hQ s.covariance hc hψ.interior ha hi hg hδ
    (hr m 0) hct (fun k => (hM k).mono fun _ hl =>
      hl.mono (min_le_min_left _ (min_le_right _ _))) hW hx
  have hU : U.letter = bits ρ := MonoidHom.ext hletter
  rw [← hU] at he hC
  obtain ⟨V,_,_,hW',hU'⟩ := assemble hν hS hp hQ s hw ho hk hh.fixed hh.shift E
    (hs hk hh.fixed hh.shift E hV) U hsite hW he hC hv
  refine ⟨V,hU'.trans hU,?_⟩
  rw [hW']
  exact marked s.positive h ((close hν hS hp hQ s.covariance hc hψ.interior hM hx).trans
    ((min_le_right _ _).trans (min_le_left _ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
