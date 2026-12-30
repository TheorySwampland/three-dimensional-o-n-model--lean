module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Identification
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Adjacent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Move

/-! Assemble a fixed model while retaining its almost sure approximation
by the same restarted reader. This identifies limits of joint readings
of letters and fields even when their supports overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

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
    (g : ↥(box n) → RealTest) (t : ℝ)
    (D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
    (ρ : Group3 →* Equiv.Perm A)
    (v : Model Q Δ m (A × Tag.Bits)) : Prop where
  channel : v.K = Lookup.channel ψ f g m ((width m:ℝ)^Δ) D
  action : v.U.letter = bits ρ
  marked : Marked Q v.W ψ e.val (ξ*(c.val/gain Q)) τ
  approach : ∃ W, v.W = rebase Q c W ∧ Letter.Packet.Sensor.Approaches
    (Q.map fun ω => c.val • ω) (fun j => (Letter.Packet.Sensor.step Δ v.K)^[j]
      (Tagged.reader h ψ ξ)) W
  words : ∀ L (i : ℤ) V x, Tendsto
    (fun j => entries (letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D L (move i j)) V x)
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
      {ρ : Group3 →* Equiv.Perm A} {c : Spacing} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
      {B H χ α : ℝ},
      (joint hν S p Q c).NeBot → ε ≤ η → Adapted f R ρ → Invariant ψ → Arranged g → 0 < δ →
      Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D →
      2 ≤ m → Joint hν hS h hψ ξ θ (min τ (δ/2)) g m ((width m:ℝ)^Δ) t α D →
      (∀ k : ℕ, ∀ᶠ l in joint hν S p Q c, Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t
        ((Recovery.Layer.Band.Tree.combine m)^[k] l)) →
      Wall.Contract hν S (Q.map fun ω => c.val • ω) Δ ψ f e ξ δ t g m (1/4) D →
      (∃ a, 0 < a ∧ a < 1/2 ∧ Margin (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) a) →
      Letter.Packet.Field.Small (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) →
      ∃ v : Model Q Δ m (A × Tag.Bits), Witness hν S p c h ψ ξ τ g t D ρ v := by
  obtain ⟨γ,hγ,hpred⟩ := Terminal.prediction hν hS hQ s.covariance
  obtain ⟨η,hη,hs⟩ := Letter.Packet.signal hν
  refine ⟨min γ η,lt_min hγ hη,?_⟩
  intro A _ _ _ _ q r n m f R e ε d ξ τ θ δ t g ψ ρ c h hψ D B H χ α hc hε ha hi hg hδ hD
    hm₂ u hready hcontract hfit hsmall
  let _ : TopologicalSpace (A × Tag.Bits) := ⊥
  have : DiscreteTopology (A × Tag.Bits) := ⟨rfl⟩
  have : BorelSpace (A × Tag.Bits) := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  let z := (width m:ℝ)^Δ
  let K := Lookup.channel ψ f g m z D
  have hk : Mixing.Interior K := Lookup.interior ψ f g m z D
  have ho : (0 : Site) ∉ K.cell := Lookup.omitted ψ f g m z D
  have hm : 0 < m := lt_of_lt_of_le (by norm_num : 0 < 2) hm₂
  have hw : 2 < (width m:ℝ) := by exact_mod_cast (show 2 < width m by unfold width; omega)
  have hΔ := s.covariance
  have hu := u.rule
  obtain ⟨T,v,hv,hT,haxis⟩ := hu.stationary hp hQ hΔ hc hm (hready 0)
  obtain ⟨a,ha₀,ha₁,hmargin⟩ := hfit
  obtain ⟨W,hW,hx⟩ := Letter.Packet.Field.realize
    (Sphere.conformal_map hΔ c.val) hk hv ha₀ ha₁ hmargin (Tagged.tight h ξ hψ)
    (Lookup.summable hu hp hQ hΔ hc hready) hT
  have hM := Symmetry.fixed_match hu hready
  obtain ⟨he,hC⟩ := Symmetry.calibrated hν hS hp hQ hΔ hc hψ ha hi hg hD hδ (hready 0)
    hcontract
    (fun k => (hM k).mono fun _ hl => hl.mono (min_le_min_left _
      ((min_le_left _ _).trans (min_le_right _ _)))) hW hx
  have hmark : Marked Q (rebase Q c W) ψ e.val (ξ*(c.val/gain Q)) τ :=
    Letter.Packet.Field.marked s.positive h ((Symmetry.close hν hS hp hQ hΔ hc hψ hM hx).trans
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨hall,U,hsite,hletter⟩ := Symmetry.identify hν hS hp hQ hΔ hc h hψ ha hi hg hD
    (fun k => (hM k).mono fun _ hx => hx.mono (min_le_left _ _)) hv hT
  have ht := Tagged.tight h ξ hψ
  have h₁ : Visits ν γ hk v :=
    fun t j hj => Separation.relax (hall t j hj) (hε.trans (min_le_left _ _))
  have h₂ : Visits ν η hk v :=
    fun t j hj => Separation.relax (hall t j hj) (hε.trans (min_le_right _ _))
  have hperm : U.letter = bits ρ := MonoidHom.ext hletter
  rw [← hperm] at he hC
  rw [← hv.table, ← draw_rescale] at hT
  obtain ⟨E,_⟩ := hpred hk hv.fixed (ht.rescale c).local hT h₁
  obtain ⟨V,hK,hq,hW',hU⟩ := assemble hν hS hp hQ s hw ho hk hv.fixed hv.shift E
    (hs hk hv.fixed hv.shift E h₂) U hsite hW he hC hsmall
  refine ⟨V,hK,hU.trans hperm,?_,⟨W,hW',?_⟩,?_,visits_transport hK.symm hq.symm hall⟩
  · rwa [hW']
  · rwa [hK]
  intro L i B x
  rw [hq]
  exact (haxis L B x).comp (fixed_move hν hS hp hQ (scales hΔ) (log_width hm) _ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
