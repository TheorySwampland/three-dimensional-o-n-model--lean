module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Turn

/-! Physical potentials for the finite lookup rule. They are fixed by the
sensor and the letter law across moment orders and floor choices. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}

theorem table_physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) :
    ∃ ε₀ > (0:ℝ),
    ∀ {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
      {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain} {ε d δ τ freq z t : ℝ}
      {g : J → RealTest} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      {D : (Tag.Slot (Piece.Row q₀ r) J → ℝ) → Law (A × Tag.Bits)} {B H χ : ℝ}
      (_ : Lookup.Rule hν hS h hψ freq δ τ g m z t D),
      Lookup.Approximation (Normalize.table J t (Tag.channel e R freq)) B H χ D →
      ε ≤ ε₀ → 0 < m → ∀ L k : ℕ, 0 < k → ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ),
        let q := Lookup.letters hν S h ψ freq g m z t D L
        let P := Lookup.masked hν hS h hψ (accepted ν g m z t L) freq g m z D L
        let F := fun i => fixed ν (q i) (P i)
        ∀ᶠ i in atTop, Potential (Spin.Table.homogeneous hν hS h hψ freq g m z t D L i) (F i) ∧
          Decays (q i) (2*k) d₀ D₀ (F i) := by
  obtain ⟨ε₀,hε₀,hgen⟩ := gen_potential hν
  refine ⟨ε₀,hε₀,?_⟩
  intro A J _ _ _ _ q₀ r m ψ f R e ε d δ τ freq z t g h hψ D B H χ u hD hε hm L k hk
  obtain ⟨B',_,hB⟩ := readings hν hS hp hw hs hm L
  obtain ⟨κ,hκ,hκ',hr⟩ := Spin.Table.reported u hD hm L
  obtain ⟨d₀,hd₀,D₀,hD₀,hgen⟩ := hgen κ hκ hκ' B' k hk
  refine ⟨d₀,hd₀,D₀,hD₀,?_⟩
  intro q P F
  have hne : Nonempty (A × Tag.Bits) := (D 0).nonempty
  filter_upwards [hr,(radius_top hm L).eventually (eventually_ge_atTop 1)] with i hi hL
  obtain ⟨_,hd,hf⟩ := hgen hi hε hL (hB i)
  have he : F i = layers hi := fixed_eq hi
  rw [he]
  exact ⟨hf _,hd⟩

theorem table_averaged (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) :
    ∃ ε₀ > (0:ℝ),
    ∀ {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
      {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain} {ε d δ τ freq z t : ℝ}
      {g : J → RealTest} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      {D : (Tag.Slot (Piece.Row q₀ r) J → ℝ) → Law (A × Tag.Bits)} {B H χ : ℝ}
      {φ : Group3 →* Equiv.Perm A} (_ : Lookup.Rule hν hS h hψ freq δ τ g m z t D),
      Lookup.Approximation (Normalize.table J t (Tag.channel e R freq)) B H χ D →
      Adapted f R φ → Invariant ψ → Compatible (bits φ) (Lookup.channel ψ f g m z D) →
      ε ≤ ε₀ → 0 < m → ∀ L k : ℕ, 0 < k → ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ),
        let q := Lookup.letters hν S h ψ freq g m z t D L
        let P := Lookup.masked hν hS h hψ (accepted ν g m z t L) freq g m z D L
        let F := fun i => averaged (bits φ) ν (q i) (P i)
        ∀ᶠ i in atTop, Symmetric (bits φ) (q i) ∧
          Potential (Spin.Table.homogeneous hν hS h hψ freq g m z t D L i) (F i) ∧
          Decays (q i) (2*k) d₀ D₀ (F i) := by
  obtain ⟨ε₀,hε₀,hphys⟩ := table_physical hν hS hp hw hs
  refine ⟨ε₀,hε₀,?_⟩
  intro A J _ _ _ _ q₀ r m ψ f R e ε d δ τ freq z t g h hψ D B H χ φ u hD hφ hi hK hε hm L k hk
  obtain ⟨_,_,_,hr⟩ := Spin.Table.reported u hD hm L
  obtain ⟨d₀,hd₀,D₀,hD₀,hh⟩ := hphys u hD hε hm L k hk
  have hR : Respects (bits φ) (Lookup.channel ψ f g m z D) := hK
  refine ⟨d₀,hd₀,D₀,hD₀,?_⟩
  intro q P F
  filter_upwards [hh,hr] with i ht hr
  have hsym : Symmetric (bits φ) (q i) :=
    symmetric_reported hν hr (Spin.Table.masked_turn hν hS h hψ hφ hi _ freq hK L i)
  exact ⟨hsym,hsym.average_potential hR hr.entries_pos _ hd₀ (by omega) ht.2 ht.1,
    hsym.average_decays hr.entries_pos (by omega) ht.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
