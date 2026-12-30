module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exchange of the letter of the first cell in a set and in the
part of the set near this cell. The bound is a function of the letters
in a box and of the spins, which is itself bounded, and its mean under
the joint report of both letters is exponentially small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Probe
open Block (tile region)
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band (domain)
open UniqueCFT.Report (Law)
open Stress.Fixed.Gap.Report (Test)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C] {L N : ℕ}
    {P : Sensor F 0 L} {K : F → Law C} {S : Set Site} {κ : ℝ}

/-- Only the used letters enter the resampled law. -/
theorem resample_used {Q : Sensor C 0 L} {y w : Word (F × C) N}
    (h : ∀ i, (i.val ∈ S → (w i).1 = (y i).1) ∧ (i.val ∉ S → (w i).2 = (y i).2)) (T : Finset Site)
    (σ : Ω) {f : Ω → ℝ} (hf : Measurable f) :
    (∫ τ, f τ ∂(resample (mix P Q S) w T σ).toMeasure) =
      ∫ τ, f τ ∂(resample (mix P Q S) y T σ).toMeasure := by
  have he : (mix P Q S).weight w = (mix P Q S).weight y := funext fun τ => by
    change ∏ i, ((mix P Q S).read τ i.val).mass (w i) = ∏ i, ((mix P Q S).read τ i.val).mass (y i)
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i.val ∈ S
    · rw [mix_in hi,mix_in hi,(h i).1 hi]
    · rw [mix_out hi,mix_out hi,(h i).2 hi]
  rw [resample_mean hf,resample_mean hf,part,part,he]

section
variable [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]

theorem refill_test {Z : Word (F × C) N × Ω → ℝ} {B : ℝ} (hZ : Test Z B) :
    ∃ B', Test (fun q : Word (F × C) N × Ω => refill S (fun y => Z (y,q.2)) q.1) B' := by
  have hm (y : Word (F × C) N) : Measurable fun σ => Z (y,σ) := hZ.1.comp measurable_prodMk_left
  refine ⟨∑ z : Word (F × C) N, ∑ y : Word (F × C) N, (∏ i, fill S i.val (z i) (y i))*B,
    measurable_from_prod_countable_right fun z =>
      (show Measurable fun σ => ∑ y : Word (F × C) N, (∏ i, fill S i.val (z i) (y i))*Z (y,σ) from
        Finset.measurable_sum _ fun y _ => (hm y).const_mul _),
    fun q => ?_⟩
  have hw (z y : Word (F × C) N) : 0 ≤ ∏ i, fill S i.val (z i) (y i) := prod_nonneg fun i _ => fill_nonneg ..
  have hB : 0 ≤ B := (abs_nonneg _).trans (hZ.2 q)
  calc
    _ ≤ ∑ y : Word (F × C) N, (∏ i, fill S i.val (q.1 i) (y i))*B :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
        rw [abs_mul,abs_of_nonneg (hw _ _)]
        exact mul_le_mul_of_nonneg_left (hZ.2 _) (hw _ _))
    _ ≤ _ := single_le_sum (f := fun z : Word (F × C) N => ∑ y : Word (F × C) N, (∏ i, fill S i.val (z i) (y i))*B)
        (fun z _ => sum_nonneg fun y _ => mul_nonneg (hw z y) hB) (mem_univ q.1)

end

private theorem log_close {a b κ x : ℝ} (hκ : 0 < κ) (ha : κ ≤ a) (hb : κ ≤ b) (h : |a-b| ≤ x) :
    |Real.log a - Real.log b| ≤ κ⁻¹*x := by
  have hx : 0 ≤ x := (abs_nonneg _).trans h
  have hone {a b : ℝ} (ha : κ ≤ a) (hb : κ ≤ b) (h : |a-b| ≤ x) : Real.log a - Real.log b ≤ κ⁻¹*x := by
    have ha' := hκ.trans_le ha
    have hb' := hκ.trans_le hb
    rw [← Real.log_div ha'.ne' hb'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hb'.ne',div_le_iff₀ hb']
    calc
      _ ≤ x := (le_abs_self _).trans h
      _ = κ⁻¹*x*κ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  exact abs_le.mpr ⟨by linarith only [hone hb ha (by rwa [abs_sub_comm])],hone ha hb h⟩

/-- The exchange in a large set and near the cell. -/
theorem exchange_near {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C₀ c : ℝ, 0 < δ ∧ 0 < C₀ ∧ 0 < c ∧
    ∀ {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C] [MeasurableSpace F]
      [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
      {L N n : ℕ} {P : Sensor F 0 L} {K : F → Law C} {κ : ℝ}, 0 < κ → κ ≤ 1 → Floor P κ →
      Floor (coarse P K) κ → 16 ≤ n → domain n ⊆ domain N →
      (mix P (coarse P K) (earlier 0)).Small N (domain N) δ → ∀ T : Finset Site, T ⊆ box N → (0:Site) ∈ T →
      ∃ W : Word (F × C) N × Ω → ℝ, Test W (2*|Real.log κ|) ∧ (∀ q, 0 ≤ W q) ∧
        (∫ σ, ∑ z, (duo P K).weight z σ*W (z,σ) ∂ν.toMeasure) ≤
          C₀*(κ^2)⁻¹*(1+(n:ℝ))^2*Real.exp (-(c*n)) ∧
        ∀ (z : Site → F × C) (σ : Ω), |swapAt P (coarse P K) (domain n ∩ T) 0 z σ -
          swapAt P (coarse P K) T 0 z σ| ≤ W ((box N).restrict z,σ) := by
  obtain ⟨δ,C₀,c,hδ,hC₀,hc,hsep⟩ := resample_separation hν Current.bounded_twist
  refine ⟨δ,C₀,c,hδ,hC₀,hc,?_⟩
  intro F C _ _ _ _ _ _ _ _ L N n P K κ hκ hκ' hP hQ hn hnN hsmall T hT h₀
  let M := mix P (coarse P K) (earlier 0)
  have hrec := records_draw M ν N
  obtain ⟨Z,⟨B,hZ⟩,hZ₀,hZm,hZb⟩ := hsep hrec (v := 0) hn
    (by rw [move_zero]; exact fun v hv => hsmall v (hnN hv)) T h₀
  let R := fun q : Word (F × C) N × Ω => refill (earlier 0) (fun y => Z (y,q.2)) q.1
  obtain ⟨B',hR⟩ := refill_test (S := earlier 0) hZ
  have hR₀ (q : Word (F × C) N × Ω) : 0 ≤ R q := refill_bound fun y _ => hZ₀ _
  let a := 2*|Real.log κ|
  have ha : 0 ≤ a := by positivity
  have hW₀ (q : Word (F × C) N × Ω) : 0 ≤ min a ((κ^2)⁻¹*R q) :=
    le_min ha (mul_nonneg (by positivity) (hR₀ q))
  refine ⟨fun q => min a ((κ^2)⁻¹*R q),⟨measurable_const.min (hR.1.const_mul _),fun q => ?_⟩,hW₀,?_,?_⟩
  · rw [abs_of_nonneg (hW₀ q)]
    exact min_le_left _ _
  · have hZs (y : Word (F × C) N) : Integrable (fun σ => M.weight y σ*Z (y,σ)) ν.toMeasure :=
      Integrable.of_bound ((M.weight_test y).1.mul (hZ.1.comp measurable_prodMk_left)).aestronglyMeasurable
        B (.of_forall fun σ => by
          rw [Real.norm_eq_abs,abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((M.weight_test y).2 σ)).trans (hZ.2 _))
    have hav : (∫ q, Z q ∂words ((reader M).draw ν) N ⊗ₘ M.posterior ν N) =
        ∫ σ, ∑ y, M.weight y σ*Z (y,σ) ∂ν.toMeasure := by
      rw [hrec.average hZ]
      exact integral_congr_ae (.of_forall fun σ => M.integral_draw σ fun y => Z (y,σ))
    have hle (σ : Ω) : ∑ z, (duo P K).weight z σ*min a ((κ^2)⁻¹*R (z,σ)) ≤
        (κ^2)⁻¹*∑ y, M.weight y σ*Z (y,σ) := by
      rw [← refill_mean,mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) ((duo P K).weight_pos z σ).le
    calc
      _ ≤ ∫ σ, (κ^2)⁻¹*∑ y, M.weight y σ*Z (y,σ) ∂ν.toMeasure :=
        integral_mono_of_nonneg (.of_forall fun σ => sum_nonneg fun z _ =>
          mul_nonneg ((duo P K).weight_pos z σ).le (hW₀ _))
            ((integrable_finsetSum _ fun y _ => hZs y).const_mul _) (.of_forall hle)
      _ = (κ^2)⁻¹*∫ q, Z q ∂words ((reader M).draw ν) N ⊗ₘ M.posterior ν N := by
        rw [integral_const_mul,hav]
      _ ≤ (κ^2)⁻¹*(C₀*(1+(n:ℝ))^2*Real.exp (-(c*n))) := mul_le_mul_of_nonneg_left hZm (by positivity)
      _ = _ := by ring
  · intro z σ
    have hf := quot_test hκ hP hQ (z 0)
    have hT' : domain n ∩ T ⊆ box N := inter_subset_right.trans hT
    have hmem : (0:Site) ∈ domain n ∩ T := mem_inter.mpr ⟨by simp [domain,box,Fintype.mem_piFinset],h₀⟩
    have hrange (V : Finset Site) :
        κ^2 ≤ ∫ τ, quot P (coarse P K) κ (z 0) τ ∂(resample M ((box N).restrict z) V σ).toMeasure ∧
          ∫ τ, quot P (coarse P K) κ (z 0) τ ∂(resample M ((box N).restrict z) V σ).toMeasure ≤ 1 := by
      have hi := hf.integrable (resample M ((box N).restrict z) V σ).toMeasure
      constructor
      · simpa using integral_mono (integrable_const (κ^2)) hi fun τ => (quot_bounds hκ hP hQ (z 0) τ).1
      · simpa using integral_mono hi (integrable_const (1:ℝ)) fun τ => (quot_bounds hκ hP hQ (z 0) τ).2
    rw [swap_mean hκ hT' hmem,swap_mean hκ hT h₀,sub_sub_sub_cancel_left]
    refine le_min ?_ ?_
    · have hlog {x : ℝ} (h : κ^2 ≤ x ∧ x ≤ 1) : -a ≤ Real.log x ∧ Real.log x ≤ 0 := by
        have h₁ := Real.log_le_log (by positivity) h.1
        rw [Real.log_pow] at h₁
        have h₂ := abs_of_nonpos (Real.log_nonpos hκ.le hκ')
        exact ⟨by simp only [a,h₂]; push_cast at h₁; linarith only [h₁],
          Real.log_nonpos ((by positivity : (0:ℝ) ≤ κ^2).trans h.1) h.2⟩
      have h₁ := hlog (hrange T)
      have h₂ := hlog (hrange (domain n ∩ T))
      exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩
    · refine log_close (by positivity) (hrange T).1 (hrange _).1 ?_
      refine refill_bound (S := earlier 0) fun y hy => ?_
      have hh := hZb y σ _ hf (quot_depends (coarse P K) (z 0))
      rw [move_zero] at hh
      rw [resample_used hy T σ hf.1,resample_used hy (domain n ∩ T) σ hf.1,abs_sub_comm]
      exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
