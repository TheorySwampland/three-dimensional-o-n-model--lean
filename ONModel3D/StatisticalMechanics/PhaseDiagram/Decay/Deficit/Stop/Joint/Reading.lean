module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Guard
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Response
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Shelf

/-! Clipping a scalar reading on the kept event, and returning the stopped column to the
original law. Both operations use the same stop for all readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report Ladder
open Schatten (clock halted)
open scoped Classical

variable {Ω V I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K : ℕ} {P : Protocol V K} {q Q : V → Ω → ℝ} {pass : I → Record K → Ω → ℝ}
  {g : ℕ → Record K → Ω → ℝ} (h : Keeping P q pass g) (hq : Regular q μ)
  {F f : Ω → ℝ} {r : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The clipped reading is bounded everywhere. No division by a positive variance is needed. -/
theorem normalize (hF : Measurable F) (hr : 0 ≤ r) :
    ∃ f : Ω → ℝ, Walk.Tame μ f ∧ (∀ ω, |f ω| ≤ 1) ∧
      ∀ ω, |F ω| ≤ r → F ω = r * f ω := by
  let f (ω : Ω) := if |F ω| ≤ r then F ω / r else 0
  have hm : Measurable f := Measurable.ite (measurableSet_le hF.abs measurable_const)
    (hF.div_const _) measurable_const
  have hf (ω) : |f ω| ≤ 1 := by
    unfold f
    split_ifs with hw
    · rw [abs_div,abs_of_nonneg hr]
      exact div_le_one_of_le₀ hw hr
    · norm_num
  refine ⟨f,⟨hm.aestronglyMeasurable,1,hf⟩,hf,fun ω hw => ?_⟩
  rw [show f ω = F ω / r from ite_eq_left hw]
  rcases hr.eq_or_lt with hr | hr
  · rw [← hr,zero_mul]
    exact abs_nonpos_iff.mp (hw.trans_eq hr.symm)
  · rw [mul_div_cancel₀ _ hr.ne']

theorem column_factor (hQ : ∀ x, Walk.Tame μ (Q x)) (hf : Walk.Tame μ f)
    (hF : ∀ ξ ω, g K ξ ω = 1 → F ω = r * f ω)
    (k : ℕ) (ξ : Record K) (a : Walk.Entry V) :
    P.column q μ (g K) Q F k ξ a = r * (h.walk hq).single Q f k ξ a := by
  have hT : Tensor.third (fun U => P.kept q μ (g K) k (fun _ => U) ξ) Q a.2 =
      (h.walk hq).reading Q k ξ a :=
    third_congr hQ (fun _ ht => (keep_mean h hq k ξ ht).symm) _
  rw [Protocol.column,hT,Walk.single,keep_mean h hq k ξ
    (hf.mul ((h.walk hq).tame_reading hQ _ _ _)),Protocol.kept,Protocol.kept,
    ← mul_div_assoc,← P.cond_smul]
  congr 1
  refine P.cond_congr fun η _ ω => ?_
  rcases h.indicator K η ω with h₀ | h₁
  · simp [h₀]
  · rw [hF η ω h₁]
    ring

variable {n X : Type} [Fintype n] {e : n → ℕ} {act : ℕ → Record K → Prop}

omit [Fintype n] in
theorem at_vector (c : n → ℝ) (p : n → X) (hact : ∀ k, Known k (act k))
    {Z : ℕ → Record K → X → ℝ} (hZ : ∀ k, Known k (Z k)) {t : ℕ} (ht : t ≤ K) :
    At (clock act K) (vector e c p (halted act Z) t) := by
  intro k ξ ξ' hξ hs
  ext a
  have h₁ := at_halted hact hZ ((min_le_left t (e a)).trans ht) k ξ ξ' hξ hs
  simp only [vector,h₁]

/-- The squared change in a frozen vector. -/
def variation (e : n → ℕ) (c : n → ℝ) (p : n → X) (act : ℕ → Record K → Prop)
    (Z : ℕ → Record K → X → ℝ) (ξ : Record K) : ℝ :=
  ‖vector e c p (halted act Z) K ξ - vector e c p (halted act Z) 0 ξ‖ ^ 2

theorem at_variation (c : n → ℝ) (p : n → X) (hact : ∀ k, Known k (act k))
    {Z : ℕ → Record K → X → ℝ} (hZ : ∀ k, Known k (Z k)) :
    At (clock act K) (variation e c p act Z) := by
  intro k ξ ξ' hξ hs
  rw [variation,variation,at_vector (e := e) c p hact hZ (le_refl K) k ξ ξ' hξ hs,
    at_vector (e := e) c p hact hZ (Nat.zero_le K) k ξ ξ' hξ hs]

theorem variation_factor (c : n → ℝ) (p : n → X)
    {Z W : ℕ → Record K → X → ℝ} (hz : ∀ k ξ a, Z k ξ a = r * W k ξ a)
    (ξ : Record K) : variation e c p act Z ξ = r^2 * variation e c p act W ξ := by
  have h₁ (t : ℕ) :
      vector e c p (halted act Z) t ξ = r • vector e c p (halted act W) t ξ := by
    ext a
    simp only [vector,halted,hz,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
    ring
  rw [variation,variation,h₁,h₁,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

/-- An arbitrary bounded reading on the kept event uses the same estimate, multiplied
by twice the square of its bound. -/
theorem transfer_column {δ : ℝ} (b : Guard P q μ (g K) δ act)
    (hQ : ∀ x, Walk.Tame μ (Q x)) (hF : Measurable F) (hr : 0 ≤ r)
    (hf : ∀ ξ ω, g K ξ ω = 1 → |F ω| ≤ r)
    (e : n → ℕ) (c : n → ℝ) (p : n → Walk.Entry V)
    {a : ℝ} (hc : ∀ f : Ω → ℝ, Walk.Tame μ f → (∀ ω, |f ω| ≤ 1) →
      (b.system h hq).chance.tree.mean
        (variation e c p act ((h.walk hq).single Q f)) ≤ a) :
    P.mean q μ (variation e c p act (P.column q μ (g K) Q F)) ≤ r^2 * (2 * a) := by
  obtain ⟨f,hfm,hf',he⟩ := normalize (μ := μ) hF hr
  have h₁ := column_factor h hq hQ hfm (F := F) (r := r) fun ξ ω hg => he ω (hf ξ ω hg)
  rw [funext (variation_factor (e := e) (act := act) c p h₁),P.mean_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
  exact (b.transfer h hq (at_variation c p b.known ((h.walk hq).known_single Q f))
    (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (hc f hfm hf') zero_le_two)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
