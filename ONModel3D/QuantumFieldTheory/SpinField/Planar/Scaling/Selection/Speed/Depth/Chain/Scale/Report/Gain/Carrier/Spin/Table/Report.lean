module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Approximation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Spread
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Support

/-! The initial alphabet floor survives the harmonic table at each
step. A single floor and the original locality threshold therefore
apply to every late record, independently of the restart mask. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {D : (Tag.Slot (Piece.Row q₀ r) J → ℝ) → Law (A × Tag.Bits)} {B H χ : ℝ}

theorem masked_floor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (freq : ℝ) (g : J → RealTest) (m : ℕ)
    (z : ℝ) {t : ℝ}
    (hD : Lookup.Approximation (Normalize.table J t (Tag.channel e R freq)) B H χ D) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ (G : ℕ → Prop) (L n : ℕ),
      Floor (Lookup.masked hν hS h hψ G freq g m z D L n) κ := by
  obtain ⟨κ,hκ,hmass⟩ := Tag.channel_lower e R freq
  have hu : ∀ x a, κ ≤ (D x).mass a :=
    Lookup.Symmetry.preserves_lower hD (fun _ a => hmass _ a)
  have hideal (s : ℕ) (σ : SpinConfiguration 2) (i : Site) (a : A × Tag.Bits) :
      κ ≤ ((Tag.ideal ν ψ f R h.continuous e freq s).read σ i).mass a := hmass _ a
  have hone : κ ≤ 1 := by
    have h₁ := hideal 0 (Stress.Fixed.exterior 0) 0
    obtain ⟨a⟩ := ((Tag.ideal ν ψ f R h.continuous e freq 0).read (Stress.Fixed.exterior 0) 0).nonempty
    exact (h₁ a).trans (Law.le_one _ a)
  refine ⟨κ,hκ,hone,fun G L n => ?_⟩
  cases n with
  | zero =>
    intro σ i a
    simp only [Lookup.masked,Chain.report,Tagged.original hν hS h hψ freq]
    exact hideal _ σ i a
  | succ n =>
    intro σ i a
    by_cases hn : G n
    · simp only [Lookup.masked,Chain.report,hn,↓reduceIte]
      exact output_floor _ (fun _ _ a => hu _ a) σ i a
    · simp only [Lookup.masked,Chain.report,hn,↓reduceIte,Tagged.original hν hS h hψ freq]
      exact hideal _ σ i a

variable [MeasurableSingletonClass A]

theorem drawn (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (freq : ℝ) (g : J → RealTest) (m : ℕ)
    (z t : ℝ) (D : (Tag.Slot (Piece.Row q₀ r) J → ℝ) → Law (A × Tag.Bits)) (L n : ℕ) :
    (reader (Lookup.masked hν hS h hψ (accepted ν g m z t L) freq g m z D L n)).draw ν =
      Lookup.letters hν S h ψ freq g m z t D L n := by
  apply Clump.letters_ext
  intro N v
  rw [Reference.Sensor.draw_entries]
  exact Chain.mass (accepted ν g m z t L) (Lookup.interior ψ f g m z D) (Tagged.tight h freq hψ)
    hS (boxUnit hν) L ν n N v

theorem homogeneous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (freq : ℝ) (g : J → RealTest) (m : ℕ)
    (z t : ℝ) (D : (Tag.Slot (Piece.Row q₀ r) J → ℝ) → Law (A × Tag.Bits)) (L n : ℕ) :
    Homogeneous (Lookup.letters hν S h ψ freq g m z t D L n) := by
  rw [← drawn hν hS h hψ]
  let l := Chain.radius m L n
  let P := Lookup.masked hν hS h hψ (accepted ν g m z t L) freq g m z D L n
  have hr : Repeated l P.read := Lookup.masked_repeated hν hS h hψ _ freq g m z D L n
  let τ (i : Site) := StatisticalMechanics.shift (N := 2) (Block.center 0 l i)
  refine (reader P).homogeneous ν τ
    (fun i => (Threshold.state_of_free hν).stationary (Block.center 0 l i)) ?_
  intro i σ j
  change P.read σ (i + j) = P.read (τ i σ) j
  rw [hr σ (i+j),hr (τ i σ) j]
  unfold τ
  rw [Spin.shift_shift]
  simp only [Block.center,zero_add,smul_add]

variable {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}

/-- Every late physical law is read by its masked sensor. -/
theorem reported (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hD : Lookup.Approximation (Normalize.table J t (Tag.channel e R freq)) B H χ D) (hm : 0 < m) (L : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ n in atTop, Reported ν (Lookup.letters hν S h ψ freq g m z t D L n)
      (Lookup.masked hν hS h hψ (accepted ν g m z t L) freq g m z D L n) κ ε := by
  obtain ⟨κ,hκ,hκ',hf⟩ := Table.masked_floor hν hS h hψ freq g m z hD
  refine ⟨κ,hκ,hκ',?_⟩
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 (Tagged.stable h freq hψ hν hS)
  filter_upwards [(radius_top hm L).eventually (eventually_ge_atTop L₀)] with n hn
  let P := accepted ν g m z t L
  refine ⟨drawn hν hS h hψ freq g m z t D L n,fun N hN => ?_,
    Lookup.masked_repeated hν hS h hψ P freq g m z D L n,hκ,hκ',hf P L n⟩
  apply hL₀ _ hn N hN
  rw [Tagged.original hν hS h hψ]
  exact (((u.calibrated L P (fun _ hi => hi) n).2).mono (min_le_left _ _)).localAll _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table
