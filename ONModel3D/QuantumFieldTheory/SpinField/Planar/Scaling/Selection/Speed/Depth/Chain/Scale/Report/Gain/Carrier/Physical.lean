module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Together
import Mathlib.Tactic.Linarith

/-! Each sufficiently late physical report has a stable sensor on the actual spin law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet (PositiveScale)
open Meet.Restart
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J F : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [MeasurableSpace F] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {l : Filter ℕ} {w : ℕ → ℝ}

theorem realizes (u : Rule hν hS h hψ freq δ τ g m z t) (hm : 0 < m) (L : ℕ) :
    ∀ᶠ a in atTop, ∃ ℓ, ∃ P : Sensor (A × Tag.Bits) 0 ℓ,
      (∀ n (v : Word (A × Tag.Bits) n), P.mass ν v =
        entries (letters hν S h ψ freq g m z t L a) (box n) v) ∧
      ∀ n ≥ 4, P.Small n (domain n) ε := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (Tagged.stable h freq hψ hν hS)
  filter_upwards [(radius_top hm L).eventually (eventually_ge_atTop L₀)] with a ha
  let P := accepted ν g m z t L
  let Q := masked hν hS h hψ P freq g m z t L a
  refine ⟨Chain.radius m L a, Q, ?_, ?_⟩
  · exact Chain.mass P (T := Tagged.Omit.channel ψ f R e freq g m z t)
      Tagged.Omit.interior (Tagged.tight h freq hψ) hS (boxUnit hν) L ν a
  · intro n hn
    apply hL₀ _ ha n hn
    rw [Tagged.original hν hS h hψ]
    exact (((u.calibrated L P (fun _ hi => hi) a).2).mono (min_le_left _ _)).localAll _

theorem shifted_realizes (u : Rule hν hS h hψ freq δ τ g m z t) (hm : 0 < m) (L h₀ : ℕ)
    (hw : PositiveScale l w) (hr : Reserve l w) (hl : l ≤ atTop)
    {m' : ℕ} (hm' : 0 < m') (D : Detector F X) (p q : ℕ → ℤ → Letters F)
    (B : ℝ) {C : ℝ} (hC : 0 < C) :
    let v := fun n : ℕ => Report.layers (letters hν S h ψ freq g m z t L) (n + h₀)
    ∀ᶠ s in Gain.sample l w m' B, ∀ j : ℤ, (j.natAbs : ℝ) ≤ C * (1 - Real.log (price D p q s)) →
      ∀ i : ℕ, (i : ℝ) ≤ C * (1 - Real.log (price D p q s)) →
        ∃ ℓ, ∃ P : Sensor (A × Tag.Bits) 0 ℓ,
          (∀ n (x : Word (A × Tag.Bits) n), P.mass ν x =
            entries (Variation.shifted v s j i) (box n) x) ∧
          ∀ n ≥ 4, P.Small n (domain n) ε := by
  intro v
  let W := B + 8 * C * (m' : ℝ) + h₀
  have ht : Tendsto (fun s : Test w B => s.1.1) (Gain.sample l w m' B) l :=
    tendsto_comap.comp (first l w m' B)
  have hv := (realizes u hm L).filter_mono hl
  filter_upwards [ht.eventually (hr.all hw hv W), ht.eventually hw.large,
    Variation.sample_window hw hm' D p q B] with s hs hlarge hwindow j hj i hi
  let a := move (s.1.2.val + j + i) (s.1.1 + h₀)
  have hd : Nat.dist s.1.1 a ≤ s.1.2.val.natAbs + j.natAbs + i + h₀ := by
    unfold a move Nat.dist
    omega
  have hd' : (Nat.dist s.1.1 a : ℝ) ≤ W * Meet.window w s.1.1 := by
    refine (Nat.cast_le.mpr hd).trans ?_
    simp only [Nat.cast_add]
    have hbase := s.1.2.property
    have hwin := mul_le_mul_of_nonneg_left hwindow (mul_nonneg zero_le_two hC.le)
    have hshift := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) h₀) hlarge
    dsimp [W]
    linarith only [hbase, hj, hi, hwin, hshift]
  simpa only [Variation.shifted, v, Report.layers, a] using hs a hd'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
