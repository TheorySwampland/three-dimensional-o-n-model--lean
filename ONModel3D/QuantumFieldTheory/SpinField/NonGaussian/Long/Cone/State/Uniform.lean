module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Estimate

/-! One rate, one opening and one constant serve every arrival state with small damage. Only the allowed damage and the first scale depend on the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter QFTInfra.Foundation Threshold
open Critical (Spacing)
open Harmonic (Limit.Joint Volume.mass)
open Bridge.Prediction (Shrink)
open Height.Wave (Space)
open Long.Profile (Selected)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Spacing → SpinConfiguration 2 → Field 2}
  {η ρ ξ V c A : ℝ} {M B : ℕ} {r : Demand}

/-- Survival at depth `m` in every direction, for all states of small damage. -/
def SurvivalOn (ν : ProbabilityMeasure (SpinConfiguration 2)) (_η ρ ξ : ℝ) (M : ℕ) (r : Demand)
    (V c A : ℝ) (P : ℕ → Prop) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ n : ℕ, ∀ᶠ v in atTop, P v → ∀ S : Arrival, S.Ready M v →
    S.Wide r v → S.Small ν ρ v (1/((n:ℝ)+1)) → ∀ e : Space, ‖e‖ = 1 →
      S.survive ν v V c m e ≤
        ENNReal.ofReal (A * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m) * S.row v)

def Survival (ν : ProbabilityMeasure (SpinConfiguration 2)) (η ρ ξ : ℝ) (M : ℕ) (r : Demand)
    (V c A : ℝ) : Prop :=
  SurvivalOn ν η ρ ξ M r V c A (Selected ν η)

theorem survival_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hw : Long.Profile.Scope ν η P) (hη : 0 < η) (hη' : η < 1/8) (hξ : 0 < ξ)
    (hB : Shrink ν B) (hM : B*16 ≤ M) (hs : LimitOn ν η M ρ r P) (hp : PotentialBound) :
    ∃ V c A : ℝ, 0 < V ∧ 0 < c ∧ c ≤ 1 ∧ 0 < A ∧ SurvivalOn ν η ρ ξ M r V c A P := by
  obtain ⟨b,C,hb,hC,hbound⟩ := hp ξ hξ
  obtain ⟨n₀,hfirst⟩ := first_lower_on hν hw hη hη' hB hM hs
  let κ := 1/((n₀:ℝ)+1)
  have hκ : 0 < κ := by unfold κ; positivity
  have hb₀ : 0 < b := by linarith
  refine ⟨16*b^4/κ+1,1/(4*b),6*C,by positivity,by positivity,
    (div_le_one (by positivity)).mpr (by linarith),by positivity,fun m hm => ?_⟩
  refine select_on hν hw hη hη' (Q := fun n v S => ∀ e : Space, ‖e‖ = 1 →
    S.survive ν v (16*b^4/κ+1) (1/(4*b)) m e ≤
      ENNReal.ofReal (6*C * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m) * S.row v))
      fun k v S hk hj hv hS hr he => ?_
  by_contra! hbad
  choose e he₁ he₂ using hbad
  let 𝒰 := hyperfilter ℕ
  have hu : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨α,hα,hpos,h,hh,ht⟩ := hs v hj hv 𝒰 hu S hS hr fun ε hε => (he ε hε).filter_mono hu
  have hf : IsFiniteMeasure h := ⟨hh.trans_lt ENNReal.one_lt_top⟩
  have hl := ht (plateau 4) (plateau 1) ((plateau_window 4).mono (by norm_num))
      ((plateau_window 1).mono (by norm_num)) 1
  have hκl : κ ≤ chain (potential α (green ν v)) (plateau 1) (smear (plateau 4) h) 1 := by
    refine ge_of_tendsto hl (Eventually.filter_mono hu ?_)
    filter_upwards [hj.grows.eventually hfirst,hv,he κ hκ] with i h₁ h₂ h₃
    exact h₁ h₂ (S i) (hS i) (hr i) h₃
  have hu₁ := (chain_one hj hη hη' hα (d := 0) (smear_lipschitz hh 4).continuous
    (fun x => (smear_mem hh 4 x).1) (fun x => (smear_mem hh 4 x).2)
    fun x _ => (smear_mem hh 4 x).1).2
  have hs₂ := ball_scale (green_yukawa hj hη hη').choose_spec (green_integrable hj hη.le) one_le_two 1
  rw [mul_one] at hs₂
  have hm₁ := ball_le_mass hj hη hη' 1
  have hmass : κ/4 ≤ α * Volume.mass ν atTop v 1 := by
    have h₁ := mul_le_mul_of_nonneg_left (hs₂.trans (mul_le_mul_of_nonneg_left hm₁ (by positivity))) hα.le
    linarith only [hκl,hu₁,h₁]
  have hV : 4*b^4 < (16*b^4/κ+1)*(α * Volume.mass ν atTop v 1) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hmass (by positivity))
    have : (16*b^4/κ+1)*(κ/4) = 4*b^4 + κ/4 := by field_simp; ring
    rw [this]
    linarith only [hκ]
  have hfin := survive_limit hη hη' hj hS he₁ hu hα hpos hh ht hb hC hbound (by positivity) hV hm
  obtain ⟨i,hi⟩ := hfin.exists
  exact (he₂ i).not_ge hi

theorem survival (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8) (hξ : 0 < ξ)
    (hB : Shrink ν B) (hM : B*16 ≤ M) (hs : LimitAt ν η M ρ r) (hp : PotentialBound) :
    ∃ V c A : ℝ, 0 < V ∧ 0 < c ∧ c ≤ 1 ∧ 0 < A ∧ Survival ν η ρ ξ M r V c A :=
  survival_on hν (Long.Profile.Scope.of_vanishing hν hF hW hη hη') hη hη' hξ hB hM (hs.on _) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
