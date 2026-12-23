module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale.Result

/-! Turn a uniform estimate on single states into a statement along joint limits. The scale and the relative damage are chosen before the limit is extracted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter
open Critical (Spacing)
open Harmonic (Limit.Joint)
open Long.Profile (Selected)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Spacing → SpinConfiguration 2 → Field 2}
  {S : Arrival} {η ρ ε δ : ℝ} {M L v : ℕ} {r : Demand}

namespace Arrival

theorem Ready.mono (h : S.Ready M v) (hl : L ≤ M) : S.Ready L v :=
  ⟨h.intact.mono (Nat.mul_le_mul_right _ hl),
    fun ha => h.outside (Bridge.Prediction.region_mono _ (Nat.mul_le_mul_right _ hl) ha),h.row_pos⟩

theorem Ready.small_mono (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν)
    (hs : S.Small ν ρ v ε) (he : ε ≤ δ) : S.Small ν ρ v δ :=
  hs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Margin.bulk_pos hν v).le) h.row_pos.le))

end Arrival

theorem StateLimit.mono (h : StateLimit ν η L ρ) (hl : L ≤ M) : StateLimit ν η M ρ :=
  h.imp fun _ h => ⟨h.1,fun v hv 𝒰 hu S hS => h.2 v hv 𝒰 hu S fun i => (hS i).mono hl⟩

variable {P : ℕ → ℕ → Arrival → Prop}

/-- A failure at arbitrarily small damage and arbitrarily large scales
survives on one joint limit. -/
theorem extract (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8)
    (h : ∀ n : ℕ, ∃ᶠ v in atTop, Selected ν η v ∧ ∃ S : Arrival, S.Ready M v ∧ S.Wide r v ∧
      S.Small ν ρ v (1/((n:ℝ)+1)) ∧ ¬P n v S) :
    ∃ (k v : ℕ → ℕ) (S : ℕ → Arrival), StrictMono k ∧ Limit.Joint ν η atTop v ∧
      (∀ i, (S i).Ready M (v i)) ∧ (∀ i, (S i).Wide r (v i)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (S i).Small ν ρ (v i) ε) ∧
      ∀ i, ¬P (k i) (v i) (S i) := by
  have hh (n : ℕ) := frequently_atTop.mp (h n) n
  choose v hv hs S hS hr he hp using hh
  obtain ⟨C,hC,hc⟩ := Harmonic.Scale.control hν hF hW hη hη'
  have hg : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_id
  obtain ⟨k,hk,hj⟩ := Harmonic.Limit.extract (ν := ν) (η := η) (v := v)
    ⟨hν,hg,.of_forall hs,C,hC,hc⟩
  refine ⟨k,v ∘ k,S ∘ k,hk,hj,fun i => hS _,fun i => hr _,fun ε hε => ?_,fun i => hp _⟩
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk.tendsto_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  exact (hS _).small_mono hν (he _) (le_of_lt hi)

/-- The form with a fixed target on every joint limit. -/
theorem select (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8)
    (h : ∀ (k v : ℕ → ℕ) (S : ℕ → Arrival), StrictMono k → Limit.Joint ν η atTop v →
      (∀ i, (S i).Ready M (v i)) → (∀ i, (S i).Wide r (v i)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (S i).Small ν ρ (v i) ε) →
      ∃ i, P (k i) (v i) (S i)) :
    ∃ n : ℕ, ∀ᶠ v in atTop, Selected ν η v → ∀ S : Arrival, S.Ready M v → S.Wide r v →
      S.Small ν ρ v (1/((n:ℝ)+1)) → P n v S := by
  by_contra! hn
  obtain ⟨k,v,S,hk,hj,hS,hr,he,hp⟩ := extract hν hF hW hη hη' (P := P) (M := M) (ρ := ρ) (r := r) hn
  obtain ⟨i,hi⟩ := h k v S hk hj hS hr he
  exact hp i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
