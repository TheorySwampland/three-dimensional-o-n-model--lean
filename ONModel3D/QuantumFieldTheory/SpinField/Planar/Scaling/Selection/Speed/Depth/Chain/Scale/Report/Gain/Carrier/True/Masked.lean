module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Reported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.History.Repeated
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sensor
import Mathlib.Tactic.Linarith

/-! The physical letter laws are read by one repeated sensor at each
step. Their single letters have one common lower bound along the whole
chain, and every late sensor locates its own cell. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}

omit [Fintype J] [MeasurableSpace A] in
/-- An update with positive rules has positive letters. -/
theorem output_floor {c : Site} {L r : ℕ} {κ : ℝ} (X : Recovery.Letter.Sensor A c L)
    {K : Site → Word A r → Law A} (hK : ∀ i y a, κ ≤ (K i y).mass a) :
    Floor (Tree.one X r K).output κ := by
  intro σ i a
  let p := (Tree.one X r K).history.read σ i
  change κ ≤ ∑ y, p.mass y * (K i y).mass a
  rw [← mul_one κ,← p.total,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hK i y a) (p.positive y).le

theorem masked_floor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (freq : ℝ) (g : J → RealTest) (m : ℕ)
    (z t : ℝ) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ (G : ℕ → Prop) (L n : ℕ),
      Floor (masked hν hS h hψ G freq g m z t L n) κ := by
  obtain ⟨κ,hκ,hmass⟩ := Tag.channel_lower e R freq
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
    simp only [masked,report,Tagged.original hν hS h hψ freq]
    exact hideal _ σ i a
  | succ n =>
    intro σ i a
    by_cases hn : G n
    · simp only [masked,report,hn,↓reduceIte]
      exact output_floor _ (fun _ _ a => hmass _ a) σ i a
    · simp only [masked,report,hn,↓reduceIte,Tagged.original hν hS h hψ freq]
      exact hideal _ σ i a

variable [MeasurableSingletonClass A] {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}

/-- Every late physical law is read by its masked sensor. -/
theorem reported (u : Rule hν hS h hψ freq δ τ g m z t) (hm : 0 < m) (L : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ n in atTop, Reported ν (letters hν S h ψ freq g m z t L n)
      (masked hν hS h hψ (accepted ν g m z t L) freq g m z t L n) κ ε := by
  obtain ⟨κ,hκ,hκ',hf⟩ := masked_floor hν hS h hψ freq g m z t
  refine ⟨κ,hκ,hκ',?_⟩
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 (Tagged.stable h freq hψ hν hS)
  filter_upwards [(radius_top hm L).eventually (eventually_ge_atTop L₀)] with n hn
  let P := accepted ν g m z t L
  refine ⟨Clump.actual_draw hν hS h hψ freq g z t L n,fun N hN => ?_,
    masked_repeated hν hS h hψ P freq g m z t L n,hκ,hκ',hf P L n⟩
  apply hL₀ _ hn N hN
  rw [Tagged.original hν hS h hψ]
  exact (((u.calibrated L P (fun _ hi => hi) n).2).mono (min_le_left _ _)).localAll _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
