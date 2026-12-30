module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Cover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Action

/-! Symmetric physical potentials at all late updates. The layers can be
used in the moving comparison with a common exponential budget,
regardless of which intermediate steps are accepted. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Arranged Invariant)
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}

theorem averaged_physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) :
    ∃ ε₀ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q₀ r m N : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
      {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain} {ε d δ τ freq z t : ℝ}
      {g : ↥(box N) → RealTest} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      {φ : Group3 →* Equiv.Perm A} (_ : Rule hν hS h hψ freq δ τ g m z t),
      Adapted f R φ → Invariant ψ → Arranged g → ε ≤ ε₀ → 0 < m → ∀ L k : ℕ, 0 < k →
      ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ),
        let q := letters hν S h ψ freq g m z t L
        let P := masked hν hS h hψ (accepted ν g m z t L) freq g m z t L
        let F := fun i => averaged (bits φ) ν (q i) (P i)
        ∀ᶠ i in atTop, Symmetric (bits φ) (q i) ∧
          Potential (homogeneous hν hS h hψ freq g m z t L i) (F i) ∧ Decays (q i) (2*k) d₀ D₀ (F i) := by
  obtain ⟨ε₀,hε₀,hh⟩ := physical hν hS hp hw hs
  refine ⟨ε₀,hε₀,?_⟩
  intro A _ _ _ q₀ r m N ψ f R e ε d δ τ freq z t g h hψ φ u hφ hi hg hε hm L k hk
  obtain ⟨_,_,_,hr⟩ := reported u hm L
  obtain ⟨d₀,hd₀,D₀,hD₀,hh⟩ := hh u hε hm L k hk
  have hK : Respects (bits φ) (Tagged.Omit.channel ψ f R e freq g m z t) :=
    Tagged.Omit.kernel hφ hi hg e freq m z t
  refine ⟨d₀,hd₀,D₀,hD₀,?_⟩
  intro q P F
  filter_upwards [hh,hr] with i ht hr
  have hsym : Symmetric (bits φ) (q i) :=
    symmetric_reported hν hr (Spin.masked_covariant hφ hi hg _ _ _ _ _ _ _)
  exact ⟨hsym,hsym.average_potential hK hr.entries_pos _ hd₀ (by omega) ht.2 ht.1,
    hsym.average_decays hr.entries_pos (by omega) ht.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
