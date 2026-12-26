module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Allocate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Clock
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Match

/-! Conditional second moments of fixed readings at random endpoints, slow/cap.md (5)–(9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report Schatten

variable {V Ω n : Type} [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {f u : Record K → Ω → ℝ}
  {Z : n → Ω → ℝ} {k : ℕ} {ξ : Record K}

/-- The matrix of second moments, with the unnormalized weight `f`. -/
def frame (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (f : Record K → Ω → ℝ)
    (k : ℕ) (ξ : Record K) (Z : n → Ω → ℝ) : Matrix n n ℝ :=
  gram (fun F => P.cond q μ k (fun η ω => f η ω * F ω) ξ) Z

omit [IsProbabilityMeasure μ] in
theorem frame_mark (hr : Regular q μ) (hf : ∀ η, Integrable (f η) μ)
    (hz : ∀ a, Ladder.Walk.Tame μ (Z a)) :
    frame P q μ f k ξ Z =
      Matrix.of fun a b => ∫ ω, P.mark q μ k f ξ ω * (Z a ω * Z b ω) ∂μ := by
  ext a b
  exact cond_mark hr k hf ((hz a).mul (hz b)) ξ

omit [IsProbabilityMeasure μ] in
theorem frame_known {η : Record K} (h : Same k ξ η) (f : Record K → Ω → ℝ) (Z : n → Ω → ℝ) :
    frame P q μ f k ξ Z = frame P q μ f k η Z := by
  ext a b
  exact Protocol.known_cond (P := P) (q := q) (μ := μ)
    (Φ := fun η ω => f η ω * (Z a ω * Z b ω)) ξ η h

omit [IsProbabilityMeasure μ] in
theorem Match.frame_eq (h : Match P q k f u) (hr : Regular q μ)
    (hf : ∀ η, Integrable (f η) μ) (hu : ∀ η, Integrable (u η) μ)
    (hz : ∀ a, Ladder.Walk.Tame μ (Z a)) (ξ : Record K) :
    frame P q μ f k ξ Z = frame P q μ u k ξ Z := by
  rw [frame_mark hr hf hz,frame_mark hr hu hz]
  simp only [Protocol.mark,h ξ]

theorem mark_mono (hr : Regular q μ) (h : ∀ η ω, f η ω ≤ u η ω) (k : ℕ) (ξ : Record K) (ω : Ω) :
    P.mark q μ k f ξ ω ≤ P.mark q μ k u ξ ω :=
  div_le_div_of_nonneg_right (sum_le_sum fun η _ =>
    mul_le_mul_of_nonneg_right (h η ω) (P.like_pos hr K η ω).le) (P.sum_mass_pos hr k ξ).le

theorem frame_pos [Fintype n] (hr : Regular q μ) (hf : ∀ η, Integrable (f η) μ)
    (hf₀ : ∀ η ω, 0 ≤ f η ω) (hz : ∀ a, Ladder.Walk.Tame μ (Z a)) (k : ℕ) (ξ : Record K) :
    (frame P q μ f k ξ Z).PosSemidef := by
  have h (ω) : 0 ≤ P.mark q μ k f ξ ω :=
    div_nonneg (sum_nonneg fun η _ => mul_nonneg (hf₀ η ω) (P.like_pos hr K η ω).le)
      (P.sum_mass_pos hr k ξ).le
  rw [frame_mark hr hf hz]
  simpa only [div_one] using
    (kernel_mean (mark_integrable hr k hf ξ) h zero_le_one hz).posSemidef (fun a : n => a)

theorem frame_le [Fintype n] (hr : Regular q μ) (hf : ∀ η, Integrable (f η) μ)
    (hu : ∀ η, Integrable (u η) μ) (h : ∀ η ω, f η ω ≤ u η ω)
    (hz : ∀ a, Ladder.Walk.Tame μ (Z a)) (k : ℕ) (ξ : Record K) :
    Below (frame P q μ f k ξ Z) (frame P q μ u k ξ Z) := by
  rw [frame_mark hr hf hz,frame_mark hr hu hz]
  exact moment_below (mark_integrable hr k hf ξ) (mark_integrable hr k hu ξ)
    (mark_mono hr h k ξ) hz

theorem frame_smul (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (c : ℝ)
    (f : Record K → Ω → ℝ) (k : ℕ) (ξ : Record K) (Z : n → Ω → ℝ) :
    frame P q μ (fun η ω => c * f η ω) k ξ Z = c • frame P q μ f k ξ Z := by
  ext a b
  simp only [frame,gram,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,Protocol.cond_smul]

omit [IsProbabilityMeasure μ] in
theorem frame_sum {ι : Type} (hr : Regular q μ) (S : Finset ι)
    {F : ι → Record K → Ω → ℝ} (hF : ∀ i ∈ S, ∀ ξ, Integrable (F i ξ) μ)
    (hz : ∀ a, Ladder.Walk.Tame μ (Z a)) (k : ℕ) (ξ : Record K) :
    frame P q μ (fun η ω => ∑ i ∈ S, F i η ω) k ξ Z = ∑ i ∈ S, frame P q μ (F i) k ξ Z := by
  ext a b
  simp only [frame,gram,Matrix.of_apply,Matrix.sum_apply,sum_mul]
  exact Protocol.cond_sum hr S fun i hi η => ((hz a).mul (hz b)).integrable (hF i hi η)

theorem frame_cond (hr : Regular q μ) (f : Record K → Ω → ℝ) (Z : n → Ω → ℝ) (k : ℕ) :
    (P.tree hr).cond k (fun η => frame P q μ f K η Z) = fun ξ => frame P q μ f k ξ Z := by
  funext ξ
  ext a b
  have he : ((P.tree hr).cond k (fun η => frame P q μ f K η Z) ξ) a b =
      (P.tree hr).cond k (fun η => frame P q μ f K η Z a b) ξ := by
    simp only [Tree.cond_apply,Matrix.sum_apply,Matrix.smul_apply]
  rw [he,P.tree_cond hr]
  simp only [frame,gram,Matrix.of_apply]
  rcases le_total k K with h | h
  · exact P.cond_cond hr h
  rw [P.cond_of_le h,P.cond_of_le h (Φ := fun η ω => f η ω * (Z a ω * Z b ω))]
  exact P.cond_cond hr le_rfl

theorem frame_until (hr : Regular q μ) (f : Record K → Ω → ℝ) {τ : Record K → ℕ}
    (ht : Cut (P.tree hr) K τ) (hk : k ≤ τ ξ) {X : Record K → n → Ω → ℝ}
    (hX : ∀ η, Same k ξ η → X η = X ξ) :
    (P.tree hr).cond k (fun η => frame P q μ f (τ η) η (X η)) ξ = frame P q μ f k ξ (X ξ) := by
  rw [local_cond (Y := fun η => frame P q μ f (τ η) η (X ξ))
    (fun η he => by rw [hX η he])]
  have h := ht.cond hk (fun η => frame P q μ f K η (X ξ))
  simp only [frame_cond hr] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
