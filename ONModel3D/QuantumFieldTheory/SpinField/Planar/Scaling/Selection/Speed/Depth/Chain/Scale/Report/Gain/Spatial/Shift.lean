module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Shift
import Mathlib.Tactic.Linarith

/-! The spatial visits are uniform for actual restarts inside each logarithmic window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet (PositiveScale)
open Meet.Restart
open UniqueCFT.Report (Law)

private theorem dist_step (n h : ℕ) (j : ℤ) {k i : ℕ}
    (ha : move j (n + h) ≤ k) (hk : k < move j (n + h) + (i + 1)) :
    Nat.dist n k ≤ j.natAbs + h + i := by
  unfold move at ha hk
  unfold Nat.dist
  omega

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J F : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [MeasurableSpace F] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {l : Filter ℕ} {w : ℕ → ℝ}

theorem shifted_visits (u : Rule hν hS h hψ freq δ τ g m z t) (hm : 0 < m) (L h₀ : ℕ)
    (hw : PositiveScale l w) (hr : Reserve l w) (hl : l ≤ atTop)
    (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    {m' : ℕ} (hm' : 0 < m') (D : Detector F X) (p q : ℕ → ℤ → Letters F)
    (B : ℝ) {C : ℝ} (hC : 0 < C) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let v := fun n : ℕ => layers (letters hν S h ψ freq g m z t L) (n + h₀)
    ∀ᶠ s in sample l w m' B, ∀ j : ℤ, (j.natAbs : ℝ) ≤ C * (1 - Real.log (price D p q s)) →
      ∀ i : ℕ, (i : ℝ) ≤ C * (1 - Real.log (price D p q s)) →
      ∀ n ≥ 4, Tree.Visits ν (Variation.shifted v s j 0).toMeasure id
        (Tree.power (Meet.Terminal.rule (K := K) Tagged.Omit.interior) i) n ε := by
  intro K v
  let W := B + 8 * C * (m' : ℝ) + h₀
  have hv := (visits u hm L).filter_mono hl
  have ht : Tendsto (fun s : Test w B => s.1.1) (sample l w m' B) l :=
    tendsto_comap.comp (first l w m' B)
  filter_upwards [ht.eventually (hr.all hw (ha.and hv) W), ht.eventually hw.large,
    Variation.sample_window hw hm' D p q B] with s hs hlarge hwindow j hj i hi n hn
  let a := move (s.1.2.val + j) (s.1.1 + h₀)
  have habs : ((s.1.2.val + j).natAbs : ℝ) ≤ (s.1.2.val.natAbs : ℝ) + (j.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_add_le s.1.2.val j
  have htotal : ((s.1.2.val + j).natAbs : ℝ) + (h₀ : ℝ) + (i : ℝ) ≤ W * Meet.window w s.1.1 := by
    have hbase := s.1.2.property
    have hwindow' := mul_le_mul_of_nonneg_left hwindow (mul_nonneg zero_le_two hC.le)
    have hshift := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) h₀) hlarge
    dsimp [W]
    linarith only [habs, hbase, hj, hi, hwindow', hshift]
  have hstep (k : ℕ) (hk : a ≤ k) (hk' : k < a + (i + 1)) :
      (Nat.dist s.1.1 k : ℝ) ≤ W * Meet.window w s.1.1 := by
    have hd := Nat.cast_le (α := ℝ) |>.mpr (dist_step s.1.1 h₀ (s.1.2.val + j) hk hk')
    exact (by simpa only [Nat.cast_add] using hd : _ ≤ _).trans htotal
  have hva := (hs a (hstep a le_rfl (by omega))).2
  have hvisit := hva i (fun k hk hk' => (hs k (hstep k hk hk')).1) n hn
  simpa only [Variation.shifted, Nat.cast_zero, add_zero, v, layers, a] using hvisit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial
end
