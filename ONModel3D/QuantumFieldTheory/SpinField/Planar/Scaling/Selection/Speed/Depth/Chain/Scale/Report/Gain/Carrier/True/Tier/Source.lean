module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Result

/-! The true potential of a physical report depends only on its sensor
and the two laws. The same layers serve for every choice of floor,
precision and moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {L : ℕ}

/-- Canonical layers, extended by zero away from reported laws. -/
def fixed (ν : ProbabilityMeasure Ω) (p : Letters A) (P : Recovery.Letter.Sensor A 0 L) :
    ∀ r, Word A r → ℝ :=
  if h : ∃ κ δ, Reported ν p P κ δ then layers h.choose_spec.choose_spec else 0

theorem fixed_eq {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Recovery.Letter.Sensor A 0 L}
    {κ δ : ℝ} (h : Reported ν p P κ δ) : fixed ν p P = layers h := by
  rw [fixed,dite_eq_left (show ∃ κ δ, Reported ν p P κ δ from ⟨_,_,h⟩)]
  rfl

theorem reported_mono {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Recovery.Letter.Sensor A 0 L}
    {κ κ' ε η : ℝ} (h : Reported ν p P κ ε) (hk : 0 < κ') (hk' : κ' ≤ κ) (he : ε ≤ η) :
    Reported ν p P κ' η :=
  ⟨h.draw,fun n hn v hv => (h.small n hn v hv).trans he,h.repeated,hk,hk'.trans h.one,
    fun σ i a => hk'.trans (h.floor σ i a)⟩

end

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}

theorem readings (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) {m : ℕ} (hm : 0 < m) (L : ℕ) :
    ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ ∀ j, let r := Chain.radius m L j
      Tame ν.toMeasure B (fun σ => reading r σ - ∫ τ, reading r τ ∂ν.toMeasure) :=
  steady_tame hν (Contact.zero_field hν hS hp hw hs m L hm)

/-- Uniform estimates on the fixed layers for all sufficiently late reports. -/
theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) :
    ∃ ε₀ > (0:ℝ),
    ∀ {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
      {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain} {ε d δ τ freq z t : ℝ}
      {g : J → RealTest} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      (_ : Rule hν hS h hψ freq δ τ g m z t), ε ≤ ε₀ → 0 < m → ∀ L k : ℕ, 0 < k →
      ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ),
        let q := letters hν S h ψ freq g m z t L
        let P := masked hν hS h hψ (accepted ν g m z t L) freq g m z t L
        ∀ᶠ i in atTop, Potential (homogeneous hν hS h hψ freq g m z t L i) (fixed ν (q i) (P i)) ∧
          Decays (q i) (2*k) d₀ D₀ (fixed ν (q i) (P i)) := by
  obtain ⟨ε₀,hε₀,hgen⟩ := gen_potential hν
  refine ⟨ε₀,hε₀,?_⟩
  intro A J _ _ _ _ q₀ r m ψ f R e ε d δ τ freq z t g h hψ u hε hm L k hk
  obtain ⟨B,_,hB⟩ := readings hν hS hp hw hs hm L
  obtain ⟨κ,hκ,hκ',hr⟩ := reported u hm L
  obtain ⟨d₀,hd₀,D₀,hD₀,hgen⟩ := hgen κ hκ hκ' B k hk
  refine ⟨d₀,hd₀,D₀,hD₀,?_⟩
  intro q P
  have hne : Nonempty (A × Tag.Bits) := ((P 0).read (Stress.Fixed.exterior 0) 0).nonempty
  filter_upwards [hr,(radius_top hm L).eventually (eventually_ge_atTop 1)] with i hi hL
  obtain ⟨_,hd,hf⟩ := hgen hi hε hL (hB i)
  rw [fixed_eq hi]
  exact ⟨hf _,hd⟩

theorem energetic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) :
    ∃ ε₀ > (0:ℝ),
    ∀ {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
      {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain} {ε d δ τ freq z t : ℝ}
      {g : J → RealTest} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      (_ : Rule hν hS h hψ freq δ τ g m z t), ε ≤ ε₀ → 0 < m → ∀ L k : ℕ, 0 < k →
      ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ), Relative.Energetic hν hS h hψ freq g m z t L k d₀ D₀ := by
  obtain ⟨ε₀,hε₀,hh⟩ := physical hν hS hp hw hs
  refine ⟨ε₀,hε₀,?_⟩
  intro A J _ _ _ _ q₀ r m ψ f R e ε d δ τ freq z t g h hψ u hε hm L k hk
  obtain ⟨d₀,hd₀,D₀,hD₀,ht⟩ := hh u hε hm L k hk
  exact ⟨d₀,hd₀,D₀,hD₀,ht.mono fun i hi => ⟨_,hi⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
