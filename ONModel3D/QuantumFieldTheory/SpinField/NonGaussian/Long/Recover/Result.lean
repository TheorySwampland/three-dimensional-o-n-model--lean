module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Selection

/-! Both losses vanish against the actual incoming mass, with one lookback threshold and one radius threshold. No regular spacing of the earlier screens is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

open Relative.Probe (frame frame_inside frame_outside)
open Bridge.Prediction (observedSites mem_observedSites mem_region)
variable {y : ↥Λ} {T : Finset ↥Λ} {f : (↥Λ → ℝ) → ℝ≥0∞}
    {w : Stage Λ} {γ C K δ η τ : ℝ} {i d r N L k₀ k J : ℕ} {l : List Segment}

/-- The deficit hypothesis is used at the current radius only. The
earlier screen supplying the reserve need not belong to the family. -/
theorem recovery_on {P : ℕ → Prop}
    (hν : IsFreeBoundaryState betaChi ν) (hq : Profile.Quiet ν P)
    (hρ : 0 ≤ ρ) (hu : ρ < 3)
    (hB : Prediction.Shrink ν B) (hK : (↑(B*16:ℕ):ℝ)+1 ≤ K)
    (h₀ : 0 < k₀) (hk : 0 < k) (hη : 0 ≤ η) (ht : 0 < τ) (ht' : τ < 1)
    (he : 0 < ε) (L : ℕ) (δ : ℝ) (J : ℕ) :
    ∃ I R : ℕ, ∀ N : ℕ, ∀ l : List Segment,
      Admissible (dyadicLog (boxSum ν)) η k₀ k J N l →
      ∀ᶠ Ω : Finset Site in atTop, ∀ a : ↥Ω, ∀ i : ℕ, ∀ hi : i < l.length,
        I ≤ i → R ≤ l[i].v → P l[i].v →
          (atIndex a L N K δ τ k₀ k J l i hi).Recovered ν ρ ε := by
  let γ := 1-τ/4
  have hr : 0 ≤ 1-τ/2 := by linarith only [ht']
  have hg : 1-τ/2 < γ := by unfold γ; linarith only [ht]
  obtain ⟨C,b,hC,hp⟩ := available_on hν hq hρ hu
    (by unfold γ; linarith only [ht] : γ < 1)
  obtain ⟨c,hc,hm⟩ := Local.mean hν
  obtain ⟨I,hI⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    ((eventually_gt_atTop b).and (History.small_after_reserve hg (expenseFactor C c) he)))
  let S := Finset.Icc (I*min k₀ k) (I*max k₀ k)
  have hh (d) (hd : d ∈ S) := hI d ((Nat.le_mul_of_pos_right I (lt_min h₀ hk)).trans
    (Finset.mem_Icc.mp hd).1)
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((hp S fun d hd => (hh d hd).2.1).and hm)
  have h17 : 17 ≤ K := by
    have hh : (16:ℝ) ≤ ↑(B*16:ℕ) := by exact_mod_cast (show 16 ≤ B*16 by have := hB.1; omega)
    linarith only [hh,hK]
  refine ⟨I,R,fun n s hL => ?_⟩
  filter_upwards [Local.room L n (B*16), priced_on hL hη (fun v hv => (hR v hv).1)
    L K δ τ] with Ω hΩ hP a i hi hi' hv hs
  obtain ⟨d,hd,hgap,hM⟩ := reserve hL h₀ hk hr hi hi' a L K δ
  have hj : i-I < s.length := by omega
  have hw := earlier hL (show 8 ≤ K by linarith only [h17]) h₀ hk hr hi hj
    (Nat.sub_le ..) a L δ
  have hv' : R ≤ s[i-I].v := by
    apply hv.trans
    exact le_of_not_gt fun hn =>
      (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hn).not_ge
        ((Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^d)).trans hgap)
  have hmean : Mean ν c s[i-I].v := (hR _ hv').2
    ((hL.valid _ (List.getElem_mem hj)).record hη)
  exact hw.recover hν (hP a i hi hv hs d hd) h17
    (full hν hB rfl hΩ (hL.bounded _ (List.getElem_mem hj)) hK hmean)
    (hh d hd).1 hgap hc hC hM (hh d hd).2.2.le

theorem recovery {F : Critical.Spacing → SpinConfiguration 2 → Field 2}
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hρ : 0 ≤ ρ) (hu : ρ < 3)
    (hB : Prediction.Shrink ν B) (hK : (↑(B*16:ℕ):ℝ)+1 ≤ K)
    (h₀ : 0 < k₀) (hk : 0 < k) (hη : 0 ≤ η) (ht : 0 < τ) (ht' : τ < 1)
    (he : 0 < ε) (L : ℕ) (δ : ℝ) (J : ℕ) :
    ∃ I R : ℕ, ∀ N : ℕ, ∀ l : List Segment,
      Admissible (dyadicLog (boxSum ν)) η k₀ k J N l →
      ∀ᶠ Ω : Finset Site in atTop, ∀ a : ↥Ω, ∀ i : ℕ, ∀ hi : i < l.length,
        I ≤ i → R ≤ l[i].v →
          (atIndex a L N K δ τ k₀ k J l i hi).Recovered ν ρ ε := by
  simpa only [true_implies] using recovery_on hν
    (Profile.Quiet.of_vanishing hν hF hW (fun _ => True)) hρ hu hB hK h₀ hk hη ht ht' he L δ J

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
