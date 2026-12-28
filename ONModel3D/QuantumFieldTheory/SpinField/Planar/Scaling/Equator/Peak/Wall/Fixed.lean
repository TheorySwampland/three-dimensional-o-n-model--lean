module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Reading
import Mathlib.Tactic.Linarith

/-! At a fixed field the unnormalized heat vectors vanish. The
single-mirror detection theorem then yields vanishing of the actual
signal, without an a priori bound on the support radius sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Stress.Fixed Curvature Filter Set MeasureTheory Real
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F : Set X}
  {b : ℝ → ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {T : Template b} {t : ℕ → ℝ}

/-- No common uniform norm bound is imposed on the local readings. -/
structure AtFixed (μ : ProbabilityMeasure (SpinConfiguration 2)) (T : Template b)
    (Y : ℝ → X) (F : Set X) : Prop where
  wall : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∀ P ∈ F, Tendsto (Y ∘ t) atTop (𝓝 P) →
    ∀ u ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ᶠ i in atTop,
      prediction (T.X (t i)) (initial u (t i)) ≤ C
  mirror : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∀ P ∈ F, Tendsto (Y ∘ t) atTop (𝓝 P) →
    ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun i => Shell.mirror μ (T.X (t i)) (initial u (t i)))
      atTop (𝓝 0)

private theorem local_support (T : Template b) (ht : Tendsto t atTop atTop)
    (hs : ∀ i, ∃ n, DependsOn (T.X (t i)) (box n : Set Site)) :
    ∃ r : ℕ → ℕ, (∀ i, DependsOn (T.X (t i)) (box (r i) : Set Site)) ∧
      ∀ k, ∀ᶠ i in atTop, k * r i ≤ terminal (t i) := by
  classical
  refine ⟨fun i => Nat.find (hs i), fun i => Nat.find_spec (hs i), fun k => ?_⟩
  let u := 1 / ((k : ℝ) + 1)
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [ht.eventually (T.localize u hu)] with i hi
  have hn := Nat.find_min' (hs i) hi
  refine (Nat.mul_le_mul_left k hn).trans ?_
  have hle : (k : ℝ) * initial u (t i) ≤ terminal (t i) := by
    have hl : (initial u (t i) : ℝ) ≤ u * terminal (t i) :=
      Nat.floor_le (mul_nonneg hu.le (Nat.cast_nonneg _))
    have he : ((k : ℝ) + 1) * u = 1 := mul_one_div_cancel (by positivity)
    exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) hl
      (Nat.cast_nonneg _) (by positivity)).trans_eq (by rw [← mul_assoc, he, one_mul])
  exact_mod_cast hle

theorem AtFixed.prediction_zero (h : AtFixed μ T Y F) (hd : Shell.Detects μ)
    (ht : Tendsto t atTop atTop) {P : X} (hp : P ∈ F) (hY : Tendsto (Y ∘ t) atTop (𝓝 P)) :
    Tendsto (fun i => prediction (T.X (t i)) (terminal (t i))) atTop (𝓝 0) := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp (ht.eventually (T.bounded.and (T.localize 1 one_pos)))
  let u (i : ℕ) := t (i + N)
  have hu : Tendsto u atTop atTop := ht.comp (tendsto_add_atTop_nat N)
  have hv : Tendsto (Y ∘ u) atTop (𝓝 P) := hY.comp (tendsto_add_atTop_nat N)
  obtain ⟨r, hr, hr'⟩ := local_support T hu
    (fun i => ⟨_, (hn (i + N) (Nat.le_add_left _ _)).2⟩)
  apply (tendsto_add_atTop_iff_nat N).mp
  exact hd (terminal ∘ u) r (T.X ∘ u) (tendsto_terminal.comp hu)
    (fun i => (hn (i + N) (Nat.le_add_left _ _)).1) hr hr'
    (fun s hs hs' => h.wall _ hu _ hp hv s ⟨hs, hs'⟩)
    (fun s hs hs' => h.mirror _ hu _ hp hv s ⟨hs, hs'⟩)

theorem AtFixed.signal (h : AtFixed μ T Y F) (hd : Shell.Detects μ)
    {t₀ B : ℝ} (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B) :
    Signal Y F b t₀ B := by
  refine ⟨hb, hB, fun t ht P hp hY => ?_⟩
  have hl := (h.prediction_zero hd ht hp hY).const_mul T.A
  rw [mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    ((ht.eventually_ge_atTop t₀).mono fun _ hi => hb _ hi) (ht.eventually T.read)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
