module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Answer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Kept
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Final

/-! The response from the change of two columns, non-gaussianity/positive/active.md, and the deficit
from the change of two columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset MeasureTheory
open QuantumFieldTheory.SpinField.Critical (RealTest)

namespace Report

variable {V Ω : Type} [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {G : Record K → Ω → ℝ}

/-- The column of a reading `F` under the kept law. -/
def Protocol.column (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (G : Record K → Ω → ℝ)
    (Q : V → Ω → ℝ) (F : Ω → ℝ) (k : ℕ) (ξ : Record K) (a : Ladder.Walk.Entry V) : ℝ :=
  P.kept q μ G k (fun _ ω => F ω *
    Tensor.third (fun F => P.kept q μ G k (fun _ => F) ξ) Q a.2 ω) ξ

theorem kept_linear (hq : Regular q μ) (hG : ∀ ξ ω, 0 ≤ G ξ ω ∧ G ξ ω ≤ 1)
    (hGm : ∀ ξ, Measurable (G ξ)) {A B : Ω → ℝ} (hA : Tame A) (hB : Tame B) (c : ℝ) (k : ℕ)
    (ξ : Record K) : P.kept q μ G k (fun _ ω => A ω + c * B ω) ξ =
      P.kept q μ G k (fun _ => A) ξ + c * P.kept q μ G k (fun _ => B) ξ := by
  have hGi (ξ : Record K) : Integrable (G ξ) μ :=
    Integrable.of_bound (hGm ξ).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hG ξ ω).1]
      exact (hG ξ ω).2)
  let W := P.walk hq (fun ξ ω => (hG ξ ω).1) hGi (fun _ _ _ => 1) (fun _ _ => known_const 1)
    (fun _ _ => integrable_const 1) (fun _ _ _ => le_rfl) fun _ ξ ω => (hG ξ ω).2
  have hp : ∑ ξ' ∈ block k ξ, P.mass q μ K ξ' ≠ 0 :=
    (sum_pos (fun ξ' _ => P.mass_pos hq K ξ') ⟨ξ,mem_block.mpr (Same.refl k ξ)⟩).ne'
  have hW {F : Ω → ℝ} (hF : Tame F) : W.mean k ξ F = P.kept q μ G k (fun _ => F) ξ := by
    obtain ⟨hF,b,hb⟩ := hF
    exact P.walk_mean hq _ hGi _ _ _ _ hF.aestronglyMeasurable hb hp
  have hAB : Tame fun ω => A ω + c * B ω := by
    obtain ⟨hA,a,ha⟩ := hA
    obtain ⟨hB,b,hb⟩ := hB
    refine ⟨hA.add (hB.const_mul c),a + |c| * b,fun ω => (abs_add_le _ _).trans (add_le_add (ha ω) ?_)⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg c)
  have ht {F : Ω → ℝ} (hF : Tame F) : Ladder.Walk.Tame μ F := ⟨hF.1.aestronglyMeasurable,hF.2⟩
  rw [← hW hA,← hW hB,← hW hAB,Ladder.Walk.mean,Ladder.Walk.mean,Ladder.Walk.mean]
  have h₁ : (fun ω => W.density k ξ ω * (A ω + c * B ω)) =
      fun ω => W.density k ξ ω * A ω + c * (W.density k ξ ω * B ω) := funext fun ω => by ring
  rw [h₁,integral_add ((ht hA).integrable (W.density_integrable k ξ))
    (((ht hB).integrable (W.density_integrable k ξ)).const_mul c),integral_const_mul,add_div,
    mul_div_assoc]

/-- The first order of a column is a kept covariance. -/
theorem column_one (hq : Signal q) (hG : ∀ ξ ω, 0 ≤ G ξ ω ∧ G ξ ω ≤ 1)
    (hGm : ∀ ξ, Measurable (G ξ)) {F : Ω → ℝ} (hF : Tame F) {y : ℝ} (hy : 0 < y) (k : ℕ)
    (ξ : Record K) (x : V) : P.keptCov q μ G k F (q x) ξ =
      y * P.column q μ G (fun x ω => q x ω / y) F k ξ ⟨1,fun _ => x⟩ := by
  have hQ : Tame (q x) := ⟨hq.measurable x,1,hq.bounded x⟩
  have hFQ : Tame fun ω => F ω * q x ω := by
    obtain ⟨hF,b,hb⟩ := hF
    refine ⟨hF.mul (hq.measurable x),b,fun ω => ?_⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq.bounded x ω)).trans (hb ω)
  have h0 : Tame fun _ : Ω => (0:ℝ) := ⟨measurable_const,0,fun _ => by simp⟩
  have hr := hq.regular μ
  have hk0 : P.kept q μ G k (fun _ _ => 0) ξ = 0 := by
    simp [Protocol.kept,Protocol.cond]
  have hs {A : Ω → ℝ} (hA : Tame A) (c : ℝ) : P.kept q μ G k (fun _ ω => c * A ω) ξ =
      c * P.kept q μ G k (fun _ => A) ξ := by
    have h₁ := kept_linear (P := P) hr hG hGm h0 hA c k ξ
    simpa only [zero_add,hk0] using h₁
  by_cases h : P.cond q μ k G ξ = 0
  · simp [Protocol.keptCov,Protocol.column,Protocol.kept,h]
  · have h1 : P.kept q μ G k (fun _ _ => 1) ξ = 1 := by
      rw [Protocol.kept]
      simp only [mul_one]
      exact div_self h
    have h₂ : P.kept q μ G k (fun _ ω => q x ω / y) ξ = y⁻¹ * P.kept q μ G k (fun _ => q x) ξ := by
      rw [← hs hQ]
      simp only [div_eq_inv_mul]
    have h₃ : (fun ω => F ω * Tensor.third (fun F => P.kept q μ G k (fun _ => F) ξ)
        (fun x ω => q x ω / y) (fun _ : Fin 1 => x) ω) =
          fun ω => y⁻¹ * (F ω * q x ω + (-P.kept q μ G k (fun _ => q x) ξ) * F ω) := funext fun ω => by
      rw [Ladder.Walk.third_slot h1,h₂]
      ring
    have h₄ : Tame fun ω => F ω * q x ω + (-P.kept q μ G k (fun _ => q x) ξ) * F ω := by
      obtain ⟨hA,a,ha⟩ := hFQ
      obtain ⟨hB,b,hb⟩ := hF
      refine ⟨hA.add (hB.const_mul _),a + |-P.kept q μ G k (fun _ => q x) ξ| * b,fun ω =>
        (abs_add_le _ _).trans (add_le_add (ha ω) ?_)⟩
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg _)
    have h₅ : P.column q μ G (fun x ω => q x ω / y) F k ξ ⟨1,fun _ => x⟩ = P.kept q μ G k
        (fun _ ω => y⁻¹ * (F ω * q x ω + (-P.kept q μ G k (fun _ => q x) ξ) * F ω)) ξ :=
      congrArg (fun Z : Ω → ℝ => P.kept q μ G k (fun _ => Z) ξ) h₃
    rw [h₅,hs h₄,kept_linear hr hG hGm hFQ hF,Protocol.keptCov,← mul_assoc,mul_inv_cancel₀ hy.ne',one_mul]
    ring

end Report

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The columns of both blocks change little up to a stop which is late with a large probability.
Up to the stop the kept event has the posterior probability one half, and on the kept event the
blocks are bounded by a small power times their variance. The change is of the order of the
strength of the reports, up to a power as small as required. -/
def ColumnChange (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ γ > (0:ℝ), ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ,
    ∀ φ : RealTest, IsWindow φ → Behind φ → ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ c₁ C₁ : ℝ, 0 < c₁ → ∀ p : ℕ,
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → Late i j ν η C₀ fun R => ∃ m₀ : ℕ,
        ∀ (K m : ℕ) (P : Report.Protocol ↥(slab s ((n:ℝ)^(-a)) R) K)
          (step : ↥(slab s ((n:ℝ)^(-a)) R) × Fin m ≃ Fin K), m₀ ≤ m →
          Report.Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c₁ C₁ →
          ∃ (G : Report.Record K → SpinConfiguration N → ℝ) (act : ℕ → Report.Record K → Prop),
            (∀ ξ σ, G ξ σ = 0 ∨ G ξ σ = 1) ∧ (∀ ξ, Measurable (G ξ)) ∧
            (∀ k, Report.Known k (act k)) ∧
            (P.total (signal i j _) ν.toMeasure fun ξ σ => 1 - G ξ σ) ≤ (n:ℝ)^(-(p:ℝ)) ∧
            (∀ b ξ σ, G ξ σ = 1 → |blocks φ i j R b σ| ≤ n * variance φ i ν R) ∧
            P.mean (signal i j _) ν.toMeasure (fun ξ => open scoped Classical in
              if ∀ k < K, Schatten.live act k ξ then 0 else 1) ≤ c₁/2 ∧
            (∀ k ξ, Schatten.live act k ξ → 1/2 ≤ P.cond (signal i j _) ν.toMeasure k G ξ) ∧
            ∃ (A : ℝ) (L T J : ℕ) (H : ↥(slab s ((n:ℝ)^(-a)) R) → ℕ) (v : ℝ), 1 ≤ L ∧ 0 < v ∧
              v ≤ 1 ∧ 1 ≤ J ∧ ∀ b, P.mean (signal i j _) ν.toMeasure (fun ξ =>
                ‖Report.vector (Report.final (J := J)) (Endpoint.coef P.site m A L T H v) Report.table
                    (Schatten.halted act (P.column (signal i j _) ν.toMeasure G (scaled i j ν R _)
                      (blocks φ i j R b))) K ξ -
                  Report.vector (Report.final (J := J)) (Endpoint.coef P.site m A L T H v) Report.table
                    (Schatten.halted act (P.column (signal i j _) ν.toMeasure G (scaled i j ν R _)
                      (blocks φ i j R b))) 0 ξ‖ ^ 2) ≤
                variance φ i ν R ^ 2 * (C * τ + (n:ℝ)^(-(p:ℝ))) / 8

/-- The response follows from the change of the columns. -/
theorem response_of_change (h : Setting β ν i j) (hc : ColumnChange i j ν) : Response i j ν := by
  have hN : 2 ≤ N.val := by have := h.lower; omega
  obtain ⟨γ,hγ,η₁,hη₁,hf⟩ := Screen.faces_exist h
  obtain ⟨a,ha,ha1,hc⟩ := hc
  obtain ⟨η₂,hη₂,hc⟩ := hc γ hγ
  refine ⟨a,ha,ha1,min η₁ η₂,lt_min hη₁ hη₂,fun η hη hη' C₀ φ hφ hφb s hs hs1 => ?_⟩
  obtain ⟨c₁,hc₁,C₁,R₁,hf⟩ := hf η hη (hη'.trans (min_le_left _ _)) C₀
  refine ⟨c₁/2,by positivity,fun p => ?_⟩
  obtain ⟨n₀,hc⟩ := hc η hη (hη'.trans (min_le_right _ _)) C₀ φ hφ hφb s hs hs1 c₁ C₁ hc₁ p
  refine ⟨max n₀ 1,fun n hn => ?_⟩
  obtain ⟨C,hc⟩ := hc n ((le_max_left _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  refine ⟨C,fun τ hτ hτ1 => ?_⟩
  obtain ⟨R₂,hc⟩ := hc τ hτ hτ1
  refine ⟨max 1 (max R₁ R₂),fun R hR hrec => ?_⟩
  have hR0 : 0 < R := (le_max_left 1 _).trans hR
  obtain ⟨m₀,hc⟩ := hc R ((le_max_right _ _).trans ((le_max_right _ _).trans hR)) hrec
  have hw : 0 < (n:ℝ)^(-a) := by positivity
  have hw1 : (n:ℝ)^(-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
  obtain ⟨K,P,step,hP⟩ := hf R ((le_max_left _ _).trans ((le_max_right _ _).trans hR)) hrec s
    ((n:ℝ)^(-a)) τ hs hs1 hw hw1 hτ hτ1 (max m₀ 1) (by omega)
  obtain ⟨G,act,hG,hGm,hact,hlost,hbound,hstop,hhalf,A,L,T,J,H,v,hL,hv,hv1,hJ,hchange⟩ :=
    hc K (max m₀ 1) P step (le_max_left _ _) hP
  have hY : 0 < unit i j ν R := by
    have h₁ := Growth.double_pos h.state h.ne R
    have h₂ : (0:ℝ) < R := by exact_mod_cast hR0
    rw [unit]
    positivity
  have hG' (ξ : Report.Record K) (σ : SpinConfiguration N) : 0 ≤ G ξ σ ∧ G ξ σ ≤ 1 := by
    rcases hG ξ σ with k | k <;> rw [k] <;> norm_num
  have hq := signal_amp hN h.ne (slab s ((n:ℝ)^(-a)) R)
  refine ⟨K,max m₀ 1,P,G,Report.aliveAt act,step,Report.stable_of_change (hq.regular ν.toMeasure) hP hY
    hτ.le hG hGm hact hstop hhalf hlost hbound hL H hv hv1 hJ (fun b => P.column (signal i j _) ν.toMeasure G
      (scaled i j ν R _) (blocks φ i j R b)) (fun b k ξ x => ?_) fun b => (hchange b).trans (le_of_eq ?_)⟩
  · exact Report.column_one hq hG' hGm (tame_blocks hφ.compact hR0 b) (Real.sqrt_pos.mpr hY) k ξ x
  · field_simp

/-- The deficit follows from the change of the columns. -/
theorem has_deficit_of_change (h : Setting β ν i j) (hc : ColumnChange i j ν) : HasDeficit i j ν :=
  has_deficit_of_response h (response_of_change h hc)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
