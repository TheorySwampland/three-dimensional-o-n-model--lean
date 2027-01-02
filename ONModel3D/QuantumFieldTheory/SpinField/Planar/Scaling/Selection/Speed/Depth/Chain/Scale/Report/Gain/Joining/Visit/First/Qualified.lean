module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Columns
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Result

/-! The chosen early detector and the surveyed real field yield one stationary family, with the same normalized two-point function and calibrated columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Speed.Depth.Chain.Lookup.Symmetry
open Critical MeasureTheory NonGaussian Stress
open Gain.Ladder (tri width_tri)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open scoped Classical Topology

namespace Bare.Rooted.Stable

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} {k : ℕ}
    {H σ ε T : ℝ} {book : Flow.Mark.Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {p₀ ψ : RealTest} {c : Spacing} {e : Tag.Gain} {i j n : ℕ}
    {f : Piece.Row i j → RealTest} {R : Tag.Vector (Piece.Row i j) → Law A}
    {d₀ : ℝ} {h : Tag.Fits ν ε f R e d₀} {hψ : Stair.Interior ψ}
    {ρ : Group3 →* Equiv.Perm A} {ξ θ₀ δ₀ τ α γ t η₀ : ℝ}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Letter.Packet.Field (rebase)
open Reference (Reader)
open Meet.Restart.Tagged (reader)
open Gain.Carrier.Common (HarmonicStart)

variable {c₁ r₁ k₁ δ₁ : ℝ} {V : ℝ → Reader (A × Tag.Bits)}

open Chain.Scale.Cap.Physical (Coating)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Calibration.High.Reprice (Transport)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] [FiniteDimensional ℝ (low Q Δ 3)]
    {sp : Flow.Spectrum Q Δ}
    {E : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    (L : Chain.Scale.Cap.Physical.Layout hν S p₀ sp E q)
    {μ : Wide} {r : ℕ} {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}

open Chain.Scale.Cap.Physical (Stationary)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Chain.Lookup (Witness)
open MvPowerSeries
open Flow.Slot (table)
open Letter.Packet.Field.Symmetry (Covariant)

variable {P₀ : Calibration.Stationary.Support ψ f g D}
    {hθ : θ.val ≤ 1/10} {m : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    (s : Stationary v) (W : Fields s.coordinates (Δ+2*σ))
local notation "μ₀" => Chain.Scale.Cap.Physical.Template.withPoint (L.first.template s.setup.orthonormalBasis)
local notation "Series" => MvPowerSeries (Fin s.rank) ℝ

open Speed.Depth.Radial.Magnetic.Trace (TableData)
open Speed.Depth.Chain.Scale.Cap.Physical (Modes)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Equator.Rigid (normalizedLaw)
open scoped Chain.Scale.Nearby

variable {τ₁ : Type} [Fintype τ₁] {g₁ : τ₁ → (Fin s.rank → ℝ) → ℝ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Network.Flow.Frame κ₀} {o₀ : F₀.Tables} {ω₀ : Wide}
    (V₁ : Grade.Survey W o₀ ω₀)
    {p₁ : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    {C₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {T₁ : (Fin s.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}

variable [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)]

local notation "filt" => 𝓝[Set.ofPred (fun z : Fin s.rank → ℝ => (fun i => g₁ i z) = 0)] 0
local notation "basis" => s.setup.orthonormalBasis.toBasis
local notation "read₀" => rebase Q c (reader h ψ ξ)

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart (Columns)
local notation "axis₀" => s.setup.orthonormalBasis.toBasis.equivFunL
local notation "zero₀" => Set.ofPred (fun z : Modes v => (fun i => g₁ i (axis₀ z)) = 0)
local notation "src₀" => fun z : Modes v => Reference.line (Spherical.Moment.generate (V₁.kernel (axis₀ z)))
local notation "rows₀" => Speed.Depth.Radial.Magnetic.Trace.table basis C₀ T₁
local notation "δ₁₀" => V₁.exponent ∘ axis₀

set_option maxHeartbeats 4300000 in
theorem Chosen.columns
    (hp : Chosen (σ := σ) L s ρ μ θ hθ read₀ c₁ P₀)
    (hv : Witness hν S p₀ c h ψ ξ τ g t D ρ v)
    (hs : Δ+4*σ < 3/2) (hl : Placement.loss L.first.frame θ.val ≤ σ)
    (hw : μ.val < θ.val)
    (hs₀ : IsRawField S) (hf₀ : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀) (hΔ : Δ < 1)
    (hcov : Letter.Packet.Field.Symmetry.Covariant (bits ρ) (rebase Q c (reader h ψ ξ)))
    (ht : 0 < Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.entry v.system v.W 0 0)
    (hseed : W.seed = Speed.Depth.Radial.Magnetic.Word.Seed.physical v hv.action ht)
    (hcub : W.seed.Cubic)
    {l : ℕ} (hj : 0 < l) (hpow : width m = (3^L.a)^l)
    (hext : ∀ z : Coating (c := L.c) (d := L.d) (μ₀) μ θ,
      ∃ (D₀ : Module.End Series (κ → Series)) (X₀ : Flow.Family → Series),
        FieldPrint z.template W D₀ X₀ ∧ z.template.gain.Extends s.coordinates.drift X₀ θ)
    (hgen : Letter.Stationary.Generates (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i)) g₁)
    (han : ∀ i, AnalyticAt ℝ (g₁ i) 0)
    (htab : TableData s.coordinates.drift
      (subst s.coordinates.inverse ∘ Letter.Center.Test.words v.estimates s.setup.dynamics.Q) C₀ T₁)
    (had : Initial.Admissible F₀ ω₀ (Δ+σ))
    (hσ : 0 < σ) (hwidth : 1 < width m) (hmeas : Equator.Rigid.Measured ν S p₀)
    (hV₁ : ∀ a b, Grade.Survey.Admits (sp := sp) W s.setup.orthonormalBasis a b L.A (width m))
    (hcal : ∀ᶠ z in filt, Spherical.Pressure.Calibrated (normalizedLaw Q) p₁ C (Spherical.Moment.generate (V₁.kernel z))) :
    ∃ Φ : Reference.Family v.K s.coordinates.detector (fun z => fun i => g₁ i (axis₀ z))
        (fun _ => read₀) src₀ rows₀,
      Φ.letter 0 = v.q ∧
      Columns (𝓝[zero₀] 0) Q Δ v read₀ Φ.field δ₁₀ Φ.letter src₀ rows₀ ∧
      (∀ᶠ z in 𝓝[zero₀] 0, Spherical.Physical Q p₁ C (src₀ z) (Φ.field z)
        (V₁.kernel (axis₀ z)) (V₁.exponent (axis₀ z))) ∧
      (∀ᶠ z in 𝓝[zero₀] 0, Spherical.Data (Φ.field z)
        (V₁.kernel (axis₀ z)) (V₁.exponent (axis₀ z))) ∧
      ∀ᶠ z in 𝓝[zero₀] 0, V₁.kernel (axis₀ z) 2 ![0,0] ![0,Pi.single 0 1] = 1 := by
  have hbase := Spherical.base v hν hs₀ hf₀ hQ
  have hconf : ∀ᶠ z in filt, Critical.Interaction.Conformal (V₁.kernel z) (V₁.exponent z) :=
    eventually_nhdsWithin_iff.mpr
      (V₁.conformal hgen han hcub s.neutral s.outer s.inner hΔ hν hs₀ hf₀ hQ)
  have htests : Selection.Residue.Prepare.Tests (fun z : Modes v => fun i => g₁ i (axis₀ z))
      (fun z => Letter.Stationary.FiniteAt v.K read₀
        (Spherical.Moment.generate (V₁.kernel (axis₀ z))) (rows₀ z)) := by
    intro ι₁ _ π hπ hπ₀
    exact Chosen.tests (A := A) (κ := κ) (ι := ι) (κ₀ := κ₀)
      (τ₁ := τ₁) (g₁ := g₁) L s W V₁ hp hv hs hl hw hs₀ hf₀ hQ hΔ hcov ht hseed hcub
      hj hpow hext hgen han htab had hconf hcal π hπ hπ₀
  have hd := lt_add_of_pos_right Δ hσ
  obtain ⟨Φ,hΦ,hreal⟩ := V₁.sampled_family hgen han htab sp.positive hd had hbase hconf hcal
    htests
  have hcol := V₁.sampled_columns hgen han sp.positive hd had hν hs₀ hf₀ hmeas hQ
    L.protect hwidth hV₁ Φ hreal
  refine ⟨Φ,hΦ,hcol,hreal.mono fun _ h => h.2.1,
    hreal.mono fun _ h => (Spherical.realized h.2.1 hbase h.1).2,?_⟩
  have hz : Tendsto axis₀ (𝓝[zero₀] 0) (𝓝 0) :=
    ((axis₀).continuous.tendsto' 0 0 (map_zero _)).mono_left nhdsWithin_le_nhds
  filter_upwards [hz.eventually (V₁.amplitude hgen han),self_mem_nhdsWithin] with z hz he
  exact hz he

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
