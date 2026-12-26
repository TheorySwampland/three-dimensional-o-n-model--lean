module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Collect

/-! Restriction to a normal interval of arbitrary width, and the normalization
of both the rows and the lost weight in the segment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Report Schatten


variable {N : ℕ+} {S : Finset Site} {K r : ℕ}

open scoped Classical in
theorem group_subset {A : ℝ} {L R : ℕ} {p : ℤ} {v c : ℝ} {e : Fin r} {I J : Set ↥S}
    {W : Type} {μ : MeasureTheory.Measure (SpinConfiguration N)} {w : W → SpinConfiguration N → ℝ}
    {family : Finset W → Prop} {Q : ↥S → SpinConfiguration N → ℝ}
    {E : W → (SpinConfiguration N → ℝ) → ℝ}
    (h : Tube μ w family (fun t => groupTable A L R v p Q (E t) e J) c) (hle : I ⊆ J) :
    Tube μ w family (fun t => groupTable A L R v p Q (E t) e I) c := by
  let f (x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ I}) :
      {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J} :=
    ⟨x.val,x.property.1,hle x.property.2⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext
    (congrArg (fun x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J} => x.val) he)
  have h₁ := h.pull f hf (f := fun _ => 1) (by simp)
  simp only [one_mul] at h₁
  exact h₁

/-- Final radius and factorial. -/
def normalize (r : ℕ) (v : ℝ) := (Real.sqrt (r.factorial) * v^r)⁻¹

/-- Unmarked target for a normalized group. -/
def target (r : ℕ) := (r:ℝ)^(-(0.03 * (r:ℝ)))

namespace Trial

variable (T : Trial N S K r) {ξ : Record K} {v b : ℝ}

abbrev row (ξ : Record K) (v : ℝ) (e : Fin r) (I : Set ↥S) (k : ℕ) :=
  groupTable T.A T.L T.R v T.p T.Q (T.E k ξ) e I

theorem row_tame (ξ : Record K) (v : ℝ) (e : Fin r) (I : Set ↥S) (k : ℕ) (x) :
    Ladder.Walk.Tame T.μ (T.row ξ v e I k x) :=
  (Ladder.Walk.Tame.const _).mul (Ladder.Walk.tame_third T.tame _ _)

open scoped Classical in
theorem tube_group {s : Finset ℕ} {w : ↥s → SpinConfiguration N → ℝ}
    {family : Finset ↥s → Prop} {k : ↥s → ℕ} {I : Set ↥S} {e : Fin r} {z : Index T.R}
    (hv : 0 ≤ v) (h : Tube T.μ w family
      (fun t => T.Z (T.E (k t) ξ) e (T.region z) univ) b)
    (he : I ⊆ T.region z) :
    Tube T.μ w family (fun t => T.row ξ v e I (k t)) (normalize r v * b) :=
  group_subset (restrict_group h hv) he

open scoped Classical in
theorem groups (hb : 0 ≤ b) (h : T.Combined b ξ) (hv : 0 ≤ v) (e : Fin r) (t : ℤ)
    {u : ℝ} (hu : 1/T.R ≤ u) (hu' : u ≤ 1) :
    ∃ c, 0 ≤ c ∧ c ≤ normalize r v * b * (4 * u ^ (1/1000:ℝ)) ∧
      T.Current ξ (T.times false ξ) (T.row ξ v e (band S t u T.R)) c ∧
      T.Cost ξ (T.times true ξ) (fun k => T.row ξ v e (band S t u T.R) (k+1)) c := by
  obtain ⟨z,hz,he⟩ := Index.cover T.Rpos T.slab t u hu hu'
  have hu₀ : 0 < u := lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr T.Rpos)) hu
  have hn : 0 ≤ normalize r v := by unfold normalize; positivity
  have hz₀ := Index.pos z
  have h₀ : 0 ≤ b * Index.width z ^ (1/500:ℝ) := by positivity
  have hc := mul_nonneg hn h₀
  refine ⟨_,hc,?_,?_,?_⟩
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hn hb)
    refine (Real.rpow_le_rpow hz₀.le he (by norm_num : (0:ℝ) ≤ 1/500)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hu₀.le]
    exact mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (Real.rpow_le_rpow_of_exponent_ge hu₀ hu' (by norm_num)) (by positivity) (by norm_num)
  · have h₁ := (T.current_iff h₀ (fun _ _ => T.tame_Z _ _ _ _)).mp (h e z).1
    exact (T.current_iff hc (fun _ _ => T.row_tame _ _ _ _ _)).mpr
      (T.tube_group (k := fun i => i.val) hv h₁ hz)
  have h₂ := (T.cost_iff h₀ (fun _ _ => T.tame_Z _ _ _ _)).mp (h e z).2
  exact (T.cost_iff hc (fun _ _ => T.row_tame _ _ _ _ _)).mpr
    (T.tube_group (k := fun i => i.val+1) hv h₂ hz)

theorem normalized_loss {n : Type} (ξ : Record K) (l : Fin K)
    (X : n → SpinConfiguration N → ℝ) :
    gram (fun F => T.P.lossMean T.q T.μ T.g T.G l F ξ) X =
      (T.pi (l.val+1) ξ)⁻¹ • T.lostAt l ξ X := by
  ext i j
  simp only [lostAt,frame,gram,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,pi,Protocol.lossMean,
    loss,div_eq_inv_mul]

theorem pay {n : Type} [Fintype n] [DecidableEq n] (X : ℕ → n → SpinConfiguration N → ℝ)
    (hX : ∀ k x, Ladder.Walk.Tame T.μ (X k x))
    (h : T.Cost ξ (T.times true ξ) X b) (act : Fin K → Prop) [DecidablePred act]
    (ha : ∀ l, act l → l.val ∈ T.times true ξ) :
    Schatten.norm (7/2) (∑ l : Fin K, if act l then
      gram (fun F => T.P.lossMean T.q T.μ T.g T.G l F ξ) (X l.val) else 0) ≤ 2 * b^2 := by
  classical
  let Y (k) := T.lostAt k ξ (X k)
  have hy (k) : (Y k).PosSemidef := frame_pos T.reg (T.loss_int k) (T.loss_pos k) (hX k) _ _
  let g (l : Fin K) := if act l then (T.pi (l.val+1) ξ)⁻¹ • Y l.val else 0
  have h₀ (l) : (g l).PosSemidef := by
    unfold g
    split_ifs with hl
    · have h₁ := ((T.mem_times.mp (ha l hl)).2 rfl).1
      exact (hy _).smul (inv_nonneg.mpr (by linarith))
    exact Matrix.PosSemidef.zero
  have h₁ : Below (∑ l, g l) ((2:ℝ) • ∑ k ∈ T.times true ξ, Y k) := by
    rw [times,sum_filter,sum_range,smul_sum]
    refine Below.sum fun l _ => ?_
    by_cases hl : act l
    · have hh := T.mem_times.mp (ha l hl)
      have hπ := (hh.2 rfl).1
      rw [ite_eq_left hh]
      unfold g
      rw [ite_eq_left hl]
      exact smul_below (b := 2) (hy _) ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith))
    rw [show g l = 0 from ite_eq_right hl]
    apply below_zero
    split_ifs
    · exact (hy _).smul (by norm_num)
    rw [smul_zero]; exact Matrix.PosSemidef.zero
  simp only [normalized_loss]
  refine (norm_mono (by norm_num) (Matrix.posSemidef_sum _ fun l _ => h₀ l) h₁).trans ?_
  rw [Schatten.norm_smul (by norm_num),abs_of_pos (by norm_num)]
  exact mul_le_mul_of_nonneg_left h zero_le_two

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
