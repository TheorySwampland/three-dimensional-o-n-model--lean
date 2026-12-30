module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Adjacent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Move

/-! Assemble a fixed model while retaining its almost sure approximation
by the same restarted reader. This identifies limits of joint readings
of letters and fields even when their supports overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Meet Meet.Reading Meet.Reading.Orbit Meet.Restart Meet.Restart.Tagged
open Letter.Packet.Field
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant site site_add site_box bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ}

/-- This is the field reader of the actual lattice update. -/
structure Witness (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (c : Spacing) (h : Tag.Fits ν ε f R e d) (ψ : RealTest) (ξ τ : ℝ)
    (g : ↥(box n) → RealTest) (t : ℝ) (ρ : Group3 →* Equiv.Perm A)
    (v : Model Q Δ m (A × Tag.Bits)) : Prop where
  channel : v.K = Omit.channel ψ f R e ξ g m ((width m:ℝ)^Δ) t
  action : v.U.letter = bits ρ
  marked : Marked Q v.W ψ e.val (ξ*(c.val/gain Q)) τ
  approach : ∃ W, v.W = rebase Q c W ∧ Letter.Packet.Sensor.Approaches
    (Q.map fun ω => c.val • ω) (fun j => (Letter.Packet.Sensor.step Δ v.K)^[j]
      (Tagged.reader h ψ ξ)) W
  words : ∀ L (i : ℤ) V x, Tendsto
    (fun j => entries (letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t L (move i j)) V x)
    (axis ν S p Q m L) (𝓝 (entries v.q V x))
  visits : Visits ν ε v.interior v.q

private theorem visits_transport {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K J : Channel (width b) A} {u v : Letters A}
    {hi : Mixing.Interior K} {hj : Mixing.Interior J} {η : ℝ}
    (hK : K = J) (hq : u = v) (h : Visits ν η hi u) : Visits ν η hj v := by
  subst J
  subst v
  exact h

theorem model (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : Letter.Packet.Field.Radial.System Q Δ) :
    ∃ η > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
      {e : Tag.Gain} {ε d ξ τ θ δ t : ℝ} {g : ↥(box n) → RealTest} {ψ : RealTest}
      {ρ : Group3 →* Equiv.Perm A} {c : Spacing} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ},
      (joint hν S p Q c).NeBot → ε ≤ η → Adapted f R ρ → Invariant ψ → Arranged g → 0 < δ →
      Prepared hν hS p Q Δ c h hψ ξ θ τ δ t g m →
      Letter.Packet.Field.Small (Omit.channel ψ f R e ξ g m ((width m:ℝ)^Δ) t) →
      ∃ v : Model Q Δ m (A × Tag.Bits), Witness hν S p c h ψ ξ τ g t ρ v := by
  obtain ⟨γ,hγ,hpred⟩ := Terminal.prediction hν hS hQ s.covariance
  obtain ⟨η,hη,hs⟩ := Letter.Packet.signal hν
  refine ⟨min γ η,lt_min hγ hη,?_⟩
  intro A _ _ _ _ q r n m f R e ε d ξ τ θ δ t g ψ ρ c h hψ hc hε ha hi hg hδ u hsmall
  let _ : TopologicalSpace (A × Tag.Bits) := ⊥
  have : DiscreteTopology (A × Tag.Bits) := ⟨rfl⟩
  have : BorelSpace (A × Tag.Bits) := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  let z := (width m:ℝ)^Δ
  let K := Omit.channel ψ f R e ξ g m z t
  have hk : Mixing.Interior K := Omit.interior
  have ho : (0 : Site) ∉ K.cell := Omit.omitted
  have hm : 0 < m := lt_of_lt_of_le (by norm_num : 0 < 2) u.wide
  have hw : 2 < (width m:ℝ) := by exact_mod_cast (show 2 < width m by unfold width; omega)
  have hΔ := s.covariance
  have hu := u.joint.rule
  obtain ⟨T,v,hv,hT,haxis⟩ := hu.stationary hp hQ hΔ hc hm (u.ready 0)
  obtain ⟨a,ha₀,ha₁,hmargin⟩ := u.fit
  obtain ⟨W,hW,hx⟩ := Letter.Packet.Field.realize
    (Sphere.conformal_map hΔ c.val) hk hv ha₀ ha₁ hmargin (Tagged.tight h ξ hψ)
    (Nearby.summable hu hp hQ hΔ hc u.ready) hT
  have hM := hu.fixed_match u.ready
  obtain ⟨he,hC⟩ := calibrated hν hS hp hQ hΔ hc hψ ha hi hg hδ (u.ready 0) u.contraction
    (fun k => (hM k).mono fun _ hl => hl.mono (min_le_min_left _
      ((min_le_left _ _).trans (min_le_right _ _)))) hW hx
  have hmark : Marked Q (rebase Q c W) ψ e.val (ξ*(c.val/gain Q)) τ :=
    marked s.positive h ((close hν hS hp hQ hΔ hc hψ hM hx).trans
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hmch := Omit.matched h ψ ξ g m z t hν hS hψ
    (fun k => (hM k).mono fun _ hx => hx.mono (min_le_left _ _))
  have ht := Tagged.tight h ξ hψ
  have hl : Tendsto (fun L => law ν S (boxUnit hν) (Meet.Restart.mesh L)) (joint hν S p Q c)
      (𝓝 (Q.map fun ω => c.val • ω)) := tendsto_comap.mono_left inf_le_right
  have htest := (Tagged.regular h ψ ξ).samples ht hS (R := id) hl
  have hpass := (Tagged.stable h ξ hψ hν hS).passes hmch
  rw [← hv.table] at hT
  have hall : Visits ν ε hk v := fun t j hj => htest.visits hk hT (hpass j hj) t
  have h₁ : Visits ν γ hk v :=
    fun t j hj => Separation.relax (hall t j hj) (hε.trans (min_le_left _ _))
  have h₂ : Visits ν η hk v :=
    fun t j hj => Separation.relax (hall t j hj) (hε.trans (min_le_right _ _))
  let U : Meet.Restart.Layer.Cubic Group3 K v :=
    { site := site.comp (MonoidHom.fst _ _)
      letter := bits ρ
      add := fun w => site_add w.1
      cube := fun w => site_box w.1
      rule := Omit.kernel ha hi hg e ξ m z t
      law := fun w => Omit.invariant_limit (K := K) (Omit.kernel ha hi hg e ξ m z t w)
        (Omit.invariant_initial h ha hi hν hS hQ hΔ c.val ξ w) hT }
  rw [← draw_rescale] at hT
  obtain ⟨E,_⟩ := hpred hk hv.fixed (ht.rescale c).local hT h₁
  obtain ⟨V,hK,hq,hW',hU⟩ := assemble hν hS hp hQ s hw ho hk hv.fixed hv.shift E
    (hs hk hv.fixed hv.shift E h₂) U (fun _ => rfl) hW he hC hsmall
  refine ⟨V,hK,hU,?_,⟨W,hW',?_⟩,?_,visits_transport hK.symm hq.symm hall⟩
  · rwa [hW']
  · rwa [hK]
  intro L i B x
  rw [hq]
  exact (haxis L B x).comp (fixed_move hν hS hp hQ (scales hΔ) (log_width hm) _ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common
end
