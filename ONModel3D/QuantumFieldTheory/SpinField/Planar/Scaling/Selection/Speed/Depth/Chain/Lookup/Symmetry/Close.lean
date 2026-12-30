module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rebase.Reader

/-! The same terminal lookup can be tested at a different cluster law.
The lattice normalization in the channel is fixed independently of
the new exponent and the new magnetic unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Reference MeasureTheory NonGaussian Filter Stress Critical
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Sensor (step Approaches)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A J : Type} [Fintype A] [MeasurableSpace A]
    {q r m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ψ : RealTest} {e : Tag.Gain} {ε d z freq B : ℝ} {g : J → RealTest}
    {h : Tag.Fits ν ε f R e d} {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

theorem field_match (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hl : (Meet.Restart.joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (n : ℕ) (hm : ∀ᶠ L in Meet.Restart.joint hν S p μ c,
      Tag.Match ν B (row h ψ freq g m z D L n)
        (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L))) :
    let K := Lookup.channel ψ f g m z D
    let U := reader h ψ freq
    (∫ ω, Variation (signed ((step Δ K)^[n+1] U) U) ω
      ∂(μ.map (fun ω => c.val • ω)).toMeasure) ≤ B := by
  intro K U
  let s := fun L => Sphere.sample ν S ((combine m)^[n+1] L)
  have hs (L) : Measurable (s L) := (continuous_const_smul _).measurable.comp (hS _).1
  refine discrepancy_weak (regular_iterate Δ K (regular h ψ freq) (n+1)) (regular h ψ freq) hs
    (field_limit hν hS hp hμ hΔ hl m (n+1)) (factor_limit hν hS hp hμ hΔ hl m (n+1)) ?_
  filter_upwards [hm] with L hL
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))) (hL.global 0)
  have hv := iterate (K := K) (Lookup.interior ψ f g m z D) hν hS (tight h freq hψ) Δ n L σ
  dsimp only [K] at hv
  rw [Lookup.rule,original hν hS h hψ] at hv
  simp only [Recovery.Letter.Sensor.distance,row,hv,terminal hν hS hψ h,Tag.extent_eq,adjusted]
  rfl

variable {W : Reader (A × Tag.Bits)}

theorem close (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hl : (Meet.Restart.joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (hm : ∀ n, ∀ᶠ L in Meet.Restart.joint hν S p μ c,
      Tag.Match ν B (row h ψ freq g m z D L n)
        (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L)))
    (hw : Approaches (μ.map fun ω => c.val • ω)
      (fun n => (step Δ (Lookup.channel ψ f g m z D))^[n] (reader h ψ freq)) W) :
    (∫ ω, Variation (signed W (reader h ψ freq)) ω
      ∂(μ.map (fun ω => c.val • ω)).toMeasure) ≤ B := by
  have hi : Approaches (μ.map fun ω => c.val • ω)
      (fun _ => reader h ψ freq) (reader h ψ freq) :=
    .of_forall fun _ _ => tendsto_const_nhds
  have ht := discrepancy_convergence hw hi 1
  simp only [pow_one] at ht
  exact le_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr ht)
    (fun n => field_match hν hS hp hμ hΔ hl hψ n (hm n))

theorem normalized_close (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hl : (Meet.Restart.joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (hm : ∀ n, ∀ᶠ L in Meet.Restart.joint hν S p μ c,
      Tag.Match ν B (row h ψ freq g m z D L n)
        (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L)))
    (hw : Approaches (μ.map fun ω => c.val • ω)
      (fun n => (step Δ (Lookup.channel ψ f g m z D))^[n] (reader h ψ freq)) W)
    (hg : 0 < gain μ) :
    (∫ ω, Variation (signed (rebase μ c W) (rebase μ c (reader h ψ freq))) ω
      ∂(normalizedLaw μ).toMeasure) ≤ B := by
  have hi : Measurable (Variation (signed W (reader h ψ freq))) :=
    Finset.measurable_sum _ fun b _ => ((W.measurable b).sub ((reader h ψ freq).measurable b)).abs
  exact (Letter.Packet.Field.Radial.normed_integral c hg hi).trans_le
    (close hν hS hp hμ hΔ hl hψ hm hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
