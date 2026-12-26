module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Average

/-! Elementary estimates for weighted site averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Moderate.Variance (Tame)

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}
  {w F G : Table T R N}

theorem avg_nonneg (hP : P.Valid) (hf : ∀ i ω σ, 0 ≤ F i ω σ) : 0 ≤ avg H P F := by
  unfold avg
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun ω _ => mul_nonneg (pathMass_nonneg
      (fun r => (hP.1 r).le) hP.2.1 ω) ?_)
  rw [Record.mean_eq_integral]
  exact integral_nonneg (hf i ω)

theorem avg_mono_nonneg (hH : Continuous H) (hP : P.Valid) (hf : ∀ i ω σ, 0 ≤ F i ω σ)
    (hG : ∀ i ω, Tame (G i ω)) (h : ∀ i ω σ, F i ω σ ≤ G i ω σ) :
    avg H P F ≤ avg H P G := by
  unfold avg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left ?_ (pathMass_nonneg (fun r => (hP.1 r).le) hP.2.1 ω)) (by positivity)
  rw [Record.mean_eq_integral, Record.mean_eq_integral]
  exact integral_mono_of_nonneg (ae_of_all _ (hf i ω)) ((hG i ω).integrable hH)
    (ae_of_all _ (h i ω))

theorem tame_weight (hw : Weight hab H P j w) (i : T) (ω : Tape T R) : Tame (w i ω) :=
  ⟨hw.measurable i ω, 1, fun σ => (abs_of_nonneg (hw.nonneg i ω σ)).trans_le (hw.le_one _ _ _)⟩

theorem avg_le_one [Nonempty T] (hw : Weight hab H P j w)
    (hH : Continuous H) (hP : P.Valid) : avg H P w ≤ 1 := by
  have := avg_mono hH hP (F := w) (G := fun _ _ _ => 1) (tame_weight hw)
    (fun _ _ => Variance.tame_const 1) hw.le_one
  rwa [avg_const P hH] at this

theorem avg_le_root [Nonempty T] (hw : Weight hab H P j w) (hH : Continuous H) (hP : P.Valid) :
    avg H P w ≤ Real.sqrt (avg H P w) := by
  have h0 := avg_nonneg (H := H) hP hw.nonneg
  rw [Real.le_sqrt h0 h0, sq]
  exact mul_le_of_le_one_right h0 (avg_le_one hw hH hP)

theorem unit_weight (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (j : Fin R) :
    Weight hab H P j (fun _ _ _ => 1) :=
  ⟨fun _ _ => measurable_const, fun _ _ _ => zero_le_one, fun _ _ _ => le_rfl,
    fun _ _ _ _ _ => rfl⟩

omit [Fintype T] [DecidableEq T] in
theorem tame_mul {f g : (Vertex T → Spin N) → ℝ} (hf : Tame f) (hg : Tame g) :
    Tame (fun σ => f σ * g σ) := by
  obtain ⟨hf, M, hm⟩ := hf
  obtain ⟨hg, L, hl⟩ := hg
  refine ⟨hf.mul hg, M * L, fun σ => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hm σ) (hl σ) (abs_nonneg _) ((abs_nonneg _).trans (hm σ))

theorem tame_sq_weight (hw : Weight hab H P j w) (hF : ∀ i ω, Tame (F i ω))
    (i : T) (ω : Tape T R) : Tame (fun σ => w i ω σ * F i ω σ ^ 2) :=
  tame_mul (tame_weight hw i ω) (hF i ω).sq

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
