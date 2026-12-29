module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Parameters
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Move
import Mathlib.Tactic.Linarith

/-! Choose one physical lattice update for the base model and
for the nearby identification test. Both use the same frequency,
marker precision and action on the finite alphabet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Critical MeasureTheory NonGaussian Filter Reference Stress
open Meet Meet.Reading Meet.Reading.Orbit Meet.Restart.Tagged
open Letter.Packet.Field
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits Invariant Arranged Adapted)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

private theorem visits_transport {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K J : Channel (width b) A} {u v : Letters A}
    {hi : Mixing.Interior K} {hj : Mixing.Interior J} {η : ℝ}
    (hK : K = J) (hq : u = v) (h : Visits ν η hi u) : Visits ν η hj v := by
  subst J
  subst v
  exact h

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p) {η : ℝ} (hη : 0 < η) :
    let Δ := Equator.Law.dimension p Q
    ∃ (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (_ : Nonempty A) (ρ : Group3 →* Equiv.Perm A) (c : Spacing) (ψ : RealTest)
      (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ) (e : Tag.Gain) (ξ τ θ δ t : ℝ)
      (q r n : ℕ) (ε d : ℝ) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (h : Tag.Fits ν ε f R e d)
      (g : ↥(box n) → RealTest),
      ε ≤ η ∧ Invariant ψ ∧ Adapted f R ρ ∧ Arranged g ∧ 0 < ξ ∧ 0 < τ ∧ τ ≤ θ/2 ∧ 0 < θ ∧ 0 < δ ∧
      0 < t ∧ t ≤ 1 ∧ (Meet.Restart.joint hν S p Q c).NeBot ∧
      separates hν S p Q ψ e ξ (min τ (δ/2)) ∧
      ∀ᶠ m : ℕ in atTop,
        let z := (width m:ℝ)^Δ
        0 < m ∧ Rule hν hS h hψ.interior ξ θ (min τ (δ/2)) g m z t ∧
        (∀ᶠ L in Meet.Restart.joint hν S p Q c, Tag.Ready ν (1/2) 2 g m z t L) ∧
        ∃ v : Model Q Δ m (A × Tag.Bits),
          v.K = Omit.channel ψ f R e ξ g m z t ∧ v.U.letter = bits ρ ∧
          Marked Q v.W ψ e.val (ξ*(c.val/gain Q)) τ ∧
          (∀ L (i : ℤ) V x, Tendsto
            (fun j => entries (letters hν S h ψ ξ g m z t L (move i j)) V x)
            (axis ν S p Q m L) (𝓝 (entries v.q V x))) ∧
          Visits ν η v.interior v.q ∧ Low.Inner v ∧ Low.Outer v ∧ ∃ b, Nonempty (Low.Setup v b) := by
  intro Δ
  have s := Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ
  obtain ⟨η₀,hη₀,hs⟩ := Letter.Packet.signal hν
  obtain ⟨_,hΔ⟩ := Meet.Restart.Tagged.dimension hν hS hp hQ s.covariance
  obtain ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,ρ,ha,_,hε,hc,ψ,hψ,hi,freq₀,hf₀,hf⟩ :=
    Chain.choose hν hS hp hQ s.covariance (lt_min hη hη₀)
  obtain ⟨freq,τ₀,h₁,h₂,hτ₀,hres,hsep⟩ := parameters hν hS hp hw hQ hc hψ e hf₀
  obtain ⟨θ,hθ,hh'⟩ := hf freq h₁ h₂
  let τ := min τ₀ (θ/2)
  have hτ : 0 < τ := lt_min hτ₀ (half_pos hθ)
  obtain ⟨δ,hδ,t,ht,ht',n,g,hg,hg',hr,hm⟩ := hh' τ hτ
  refine ⟨A,fa,ma,sa,na,ρ,c,ψ,hψ,e,freq,τ,θ,δ,t,q,r,n,ε,d,f,R,h,g,
    hε.trans (min_le_left _ _),hi,ha,hg,h₁,hτ,min_le_right _ _,hθ,hδ,ht,ht',hc,
    hsep _ ((min_le_left _ _).trans (min_le_left _ _)),?_⟩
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
  let K := Omit.channel ψ f R e freq g m ((width m:ℝ)^Δ) t
  have hk : Mixing.Interior K := Omit.interior
  have ho : (0 : Site) ∉ K.cell := Omit.omitted
  obtain ⟨hm₀,hrule,hct,hM,had,T,v,hh,⟨E⟩,hV,hT,haxis,U,hsite,hletter⟩ := hm
  obtain ⟨W,hW,hx⟩ := hu freq _ t had T v hh hT
  obtain ⟨he,hC⟩ := calibrated hν hS hp hQ s.covariance hc hψ.interior ha hi hg hδ
    (hr m 0) hct (fun k => (hM k).mono fun _ hl =>
      hl.mono (min_le_min_left _ (min_le_right _ _))) hW hx
  have hU : U.letter = bits ρ := MonoidHom.ext hletter
  rw [← hU] at he hC
  obtain ⟨V,hK,hq,hW',hU'⟩ := assemble hν hS hp hQ s hw ho hk hh.fixed hh.shift E
    (hs hk hh.fixed hh.shift E (fun t j hj =>
      Meet.Separation.relax (hV t j hj) (min_le_right _ _))) U hsite hW he hC hv
  have hmark : Marked Q V.W ψ e.val (freq*(c.val/gain Q)) τ := by
    rw [hW']
    exact marked s.positive h ((close hν hS hp hQ s.covariance hc hψ.interior hM hx).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hi',he'⟩ := hres V (fun j => (hmark j).trans (min_le_left _ _))
  have hvisit : Visits ν η V.interior V.q := visits_transport (hj := V.interior) hK.symm hq.symm
    (show Visits ν η hk v from fun t j hj => Meet.Separation.relax (hV t j hj) (min_le_left _ _))
  refine ⟨hm₀,hrule,hr m 0,V,hK,hU'.trans hU,hmark,?_,hvisit,hi',he',
    Low.setup hν hS hp hQ hi' he'⟩
  intro L i B x
  rw [hq]
  exact (haxis L B x).comp
    (fixed_move hν hS hp hQ (Meet.Restart.scales s.covariance) (log_width hm₀) _ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
