module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Local

/-! Transfer the full table comparison on the original lattice
to the same fixed field reader. Every entry is tested at once,
so the comparison keeps the tolerance chosen before the alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory NonGaussian Filter Stress Critical
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ψ : RealTest} {e : Tag.Gain} {ε d z freq t B : ℝ} {g : J → RealTest}
    {h : Tag.Fits ν ε f R e d}

theorem terminal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hψ : Stair.Interior ψ) (h : Tag.Fits ν ε f R e d)
    (freq : ℝ) (N : ℕ) (σ : SpinConfiguration 2) :
    (Tag.ideal ν ψ f R h.continuous e freq N).read σ 0 =
      (reader h ψ freq).law (Sphere.sample ν S N σ) := by
  simp only [← original hν hS h hψ,Meet.Restart.sensor,Meet.Restart.box_factor,origin]
  rfl

theorem matched (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hl : (Meet.Restart.joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (n : ℕ) (hm : ∀ᶠ L in Meet.Restart.joint hν S p μ c,
      Tag.Match ν B (Omit.row h ψ freq g m z t L n)
        (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L))) :
    let K := Omit.channel ψ f R e freq g m z t
    let U := reader h ψ freq
    (∫ ω, Variation (signed ((Sensor.step Δ K)^[n+1] U) U) ω
      ∂(μ.map (fun ω => c.val • ω)).toMeasure) ≤ B := by
  intro K U
  let s := fun L => Sphere.sample ν S ((combine m)^[n+1] L)
  have hs (L) : Measurable (s L) := (continuous_const_smul _).measurable.comp (hS _).1
  refine discrepancy_weak (regular_iterate Δ K (regular h ψ freq) (n+1)) (regular h ψ freq) hs
    (field_limit hν hS hp hμ hΔ hl m (n+1)) (factor_limit hν hS hp hμ hΔ hl m (n+1)) ?_
  filter_upwards [hm] with L hL
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))) (hL.global 0)
  have hv := iterate (K := K) Omit.interior hν hS (tight h freq hψ) Δ n L σ
  dsimp only [K] at hv
  rw [Omit.rule,original hν hS h hψ] at hv
  simp only [Recovery.Letter.Sensor.distance,Omit.row,hv,terminal hν hS hψ h,
    Tag.extent_eq,adjusted]
  rfl

theorem close (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hl : (Meet.Restart.joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (hm : ∀ n, ∀ᶠ L in Meet.Restart.joint hν S p μ c,
      Tag.Match ν B (Omit.row h ψ freq g m z t L n)
        (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L)))
    {W : Reader (A × Tag.Bits)}
    (hw : Sensor.Approaches (μ.map fun ω => c.val • ω)
      (fun n => (Sensor.step Δ (Omit.channel ψ f R e freq g m z t))^[n] (reader h ψ freq)) W) :
    (∫ ω, Variation (signed W (reader h ψ freq)) ω
      ∂(μ.map (fun ω => c.val • ω)).toMeasure) ≤ B := by
  have hi : Sensor.Approaches (μ.map fun ω => c.val • ω)
      (fun _ => reader h ψ freq) (reader h ψ freq) :=
    .of_forall fun _ _ => tendsto_const_nhds
  have ht := discrepancy_convergence hw hi 1
  simp only [pow_one] at ht
  exact le_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr ht)
    (fun n => matched hν hS hp hμ hΔ hl hψ n (hm n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
