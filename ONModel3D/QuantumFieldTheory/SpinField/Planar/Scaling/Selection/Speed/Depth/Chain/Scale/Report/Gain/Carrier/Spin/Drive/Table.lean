module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Stage
import Mathlib.Tactic.Positivity

/-! The table chain meets the hypotheses of the one-step comparison
on every accepted level with the prescribed trail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Recovery.Layer.Band.Tree (grouped one)
open Meet.Restart
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Route)
open Balance (Schedule)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}

theorem table (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) :
    ∃ ε₀ > (0:ℝ), ∀ {A J : Type} [Fintype A] [Nonempty A] [Fintype J] [MeasurableSpace A]
      [MeasurableSingletonClass A] {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
      {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain} {ε d δ τ freq z t : ℝ}
      {g : J → RealTest} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      {D : (Tag.Slot (Piece.Row q₀ r) J → ℝ) → Law (A × Tag.Bits)} {B H χ : ℝ}
      {φ : Group3 →* Equiv.Perm A} (_ : Lookup.Rule hν hS h hψ freq δ τ g m z t D),
      Lookup.Approximation (Normalize.table J t (Tag.channel e R freq)) B H χ D →
      Adapted f R φ → Invariant ψ → Compatible (bits φ) (Lookup.channel ψ f g m z D) →
      ε ≤ ε₀ → 0 < m → ∀ L : ℕ, ∃ κ₀ > (0:ℝ), κ₀ ≤ 1 ∧
      let K := Lookup.channel ψ f g m z D
      let hc := Lookup.interior ψ f g m z D
      let q := Lookup.letters hν S h ψ freq g m z t D L
      let P := Lookup.masked hν hS h hψ (accepted ν g m z t L) freq g m z D L
      ∀ {η₀ κ η : ℝ} (hκ : 0 < κ), κ ≤ κ₀ → 0 < η → ε ≤ η → η ≤ η₀ →
      Physical ν η₀ → ∀ u : Route (A × Tag.Bits) (Word (A × Tag.Bits) m),
      u.kernel = Meet.Terminal.rule (K := K) hc 0 →
      ∀ l : Filter ℕ, l ≤ atTop →
      (∀ᶠ i in l, accepted ν g m z t L i ∧ u.Valid (grouped (P i) m) η) →
      ∀ μ : Schedule, Backing (bits φ) ν hc hκ η μ u l q (atLevel ν q P) := by
  obtain ⟨ε₁,h₁,hraw⟩ := Tier.table_physical hν hS hp hw hs
  obtain ⟨ε₂,h₂,havg⟩ := Tier.table_averaged hν hS hp hw hs
  obtain ⟨ε₃,h₃,hca⟩ := calibrated hν
  refine ⟨min ε₁ (min ε₂ ε₃),lt_min h₁ (lt_min h₂ h₃),?_⟩
  intro A J _ _ _ _ _ q₀ r m ψ f R e ε d δ τ freq z t g h hψ D B H χ φ u hD hφ hi hk hε hm L
  obtain ⟨κ₀,hκ₀,hκ₁,hrep⟩ := Spin.Table.reported u hD hm L
  refine ⟨κ₀,hκ₀,hκ₁,?_⟩
  intro K hc q P η₀ κ η hκ hκ' hη hε' hη' hphys w hr l hl hv μ
  let hh := Spin.Table.homogeneous hν hS h hψ freq g m z t D L
  have hb : Bounded (bits φ) κ q (atLevel ν q P) :=
    hca (P := P) hh hκ (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hrep.mono fun _ a => Tier.reported_mono a hκ hκ' le_rfl)
      (hraw u hD (hε.trans (min_le_left _ _)) hm L)
      (havg u hD hφ hi hk (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) hm L)
  obtain ⟨M,hM,ht⟩ := Tier.readings hν hS hp hw hs hm L
  refine hphys.backing hr hη hη' (hκ'.trans hκ₁) hl hm hh hM ht
    (hrep.mono fun _ a => Tier.reported_mono a hκ hκ' hε') ?_ hb μ
  filter_upwards [hv] with i he
  have hP : P (i+1) = (one (P i) m (Meet.Terminal.rule hc)).output := ite_eq_left he.1
  exact ⟨(ite_eq_left he.1).symm,hP,he.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
