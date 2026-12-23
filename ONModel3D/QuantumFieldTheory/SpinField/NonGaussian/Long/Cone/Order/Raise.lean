module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Twice

/-! The recursion for an arbitrary start weight after at least one mark. The first clock is raised to its square, which gives chains with two marks, while its small values are paid by a bounded mean time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ κ₁ κ₂ φ ψ Ψ : Space → ℝ}
  {α s ρ₀ ρ₁ ρ δ C₀ : ℝ} {l m : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞} {θ : ℝ≥0∞}

namespace Medium
variable (M : Medium) {σ : M.I → ℝ≥0∞} {L : List (M.I → ℝ≥0∞)}

theorem sum_list {K : Type*} (R : List K) (c : M.I → ℝ≥0∞) (F : K → M.I → ℝ≥0∞) :
    ∑ b, c b * (R.map fun p => F p b).sum = (R.map fun p => ∑ b, c b * F p b).sum := by
  induction R with
  | nil => simp
  | cons p R ih => simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]

/-- The distance is at most the time itself and the constant. -/
theorem miss_le (Ψ h : Space → ℝ) (α : ℝ≥0∞) : M.miss σ L Ψ h α ≤
    ((inner L).map fun p => M.pin σ p.1 Ψ p.2 h).sum + M.pin σ L Ψ [] h + α * M.tell σ L h := by
  rw [← M.watch_total,Medium.tell,load_end,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_left_comm α,← mul_add]
  refine mul_le_mul_right ?_ _
  have hf := final_scale M.graph (σ := σ) (τ := Pi.single b 1) (q := M.q) (l := L)
    (X := fun _ => 1) measurable_const α
  simp only [mul_one,final_one _ M.nonneg] at hf
  rw [← hf,← final_add _ (M.measurable_watch Ψ b)]
  exact final_mono _ M.nonneg fun r _ _ => gap_le _ _

/-- The first clock is replaced by a constant and by its square. -/
theorem miss_raise (φ : Space → ℝ) (l : List (Space → ℝ)) (Ψ h : Space → ℝ) (α : ℝ≥0∞)
    (h₀ : θ ≠ 0) (h₁ : θ ≠ ⊤) : M.miss σ ((φ :: l).map M.mark) Ψ h α ≤
      θ * (l.permutations.map fun m => M.miss σ (m.map M.mark) Ψ h α).sum +
      θ⁻¹ * ((φ :: φ :: l).permutations.map fun m => M.miss σ (m.map M.mark) Ψ h α).sum := by
  have hp (R : List (Space → ℝ)) : (R.permutations.map fun m => M.miss σ (m.map M.mark) Ψ h α).sum =
      ∑ b, M.raw h b * final M.graph σ [] (Pi.single b 1)
        (fun r => tally (R.map M.mark) M.q r * gap (M.watch Ψ b r) α) M.q := by
    unfold miss
    rw [← M.sum_list]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [final_tally _ M.nonneg _ (measurable_gap (M.measurable_watch Ψ b) α),
      ← List.map_permutations,List.map_map]
    rfl
  rw [hp,hp,miss,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_left_comm θ,mul_left_comm θ⁻¹,← mul_add]
  refine mul_le_mul_right ?_ _
  have hX := measurable_gap (M.measurable_watch Ψ b) α
  have hm (R : List (Space → ℝ)) : Measurable fun r =>
      tally (R.map M.mark) M.q r * gap (M.watch Ψ b r) α := (measurable_tally _ _).mul hX
  refine (final_order _ M.nonneg _ hX).trans ?_
  rw [← final_scale _ (hm l),← final_scale _ (hm (φ :: φ :: l)),
    ← final_add _ ((hm l).const_mul θ)]
  refine final_mono _ M.nonneg fun r _ _ => ?_
  simp only [List.map_cons,tally,List.prod_cons]
  have hs := mul_split (θ := θ) 1 (lag (M.mark φ) M.q r) h₀ h₁
  rw [one_mul,one_mul,mul_one] at hs
  refine (mul_le_mul_left (mul_le_mul_left hs _) _).trans_eq ?_
  ring

theorem spread_mono (h' : ∀ x, κ₁ x ≤ κ₂ x) (Ψ h : Space → ℝ) (α : ℝ≥0∞) :
    M.spread (M.spot κ₁) Ψ h α ≤ M.spread (M.spot κ₂) Ψ h α := by
  have hm : 0 < M.volume^2 * M.unit := mul_pos (pow_pos M.volume_pos 2) M.unit_pos
  refine Finset.sum_le_sum fun b _ => mul_le_mul_right ?_ _
  rw [final_start,final_start _ (M.spot κ₂)]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h' _) hm.le)) _
end Medium

/-- The mean time is bounded along every chain, uniformly in the small window. -/
theorem Start.miss_bounded (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G)
    (hα : 0 ≤ α) (hκ : Base κ ρ₁) (hl : Windows l ρ₀) (hh : Window h ρ₀)
    (h₀ : ρ₀ < s) (h₁ : s < ρ₁) (h₂ : ρ₁ < ρ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ δ Ψ, δ ≤ δ₁ → ρ₀ + δ ≤ s → Focus G C₀ Ψ δ → Below 𝒰
        (fun i => (M i).miss (σ i) (l.map (M i).mark) Ψ h (ENNReal.ofReal α)) fun _ => C := by
  have k₁ : ρ₀ ≤ ρ := ((h₀.trans h₁).trans h₂).le
  have hκ' := hκ.mono h₂.le
  have hcut := cut_window (h₁.trans h₂)
  obtain ⟨A,hA,ha⟩ := hσ.bounded (l ++ [ratio G κ h]) κ ((hl.mono k₁).append
    (.single (hκ'.ratio_window hG (Window.mono hh k₁)))) hκ'.window
  obtain ⟨B,hB,hb⟩ := hσ.bounded (l ++ [ratio G κ (cut s ρ)]) κ ((hl.mono k₁).append
    (.single (hκ'.ratio_window hG hcut))) hκ'.window
  obtain ⟨D,hD,hd⟩ := hσ.bounded l h (hl.mono k₁) (Window.mono hh k₁)
  obtain ⟨δ₂,hδ₂,_,ho⟩ := fine_scale hh h₀ (half_pos (one_pos (α := ℝ)))
  obtain ⟨δ₃,hδ₃,hr⟩ := hσ.rare H hG hα hκ hl hh h₀ h₁ h₂ 1 one_ne_zero
  refine ⟨1 + (A+B) + ENNReal.ofReal α * D,by simp [hA,hB,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD],
    min δ₂ δ₃,lt_min hδ₂ hδ₃,fun δ Ψ hδ hδs hΨ => ?_⟩
  have hlast := (hσ.last H.flat hG hα hκ' (hl.mono k₁) hh hδs (h₁.trans h₂) hΨ (half_pos one_pos)
    (fun x y hxy => ho x y (hxy.trans (hδ.trans (min_le_left _ _)))) fun i => .refl (M i) l).1
  refine Below.trans (.of_le (.of_forall fun i => (M i).miss_le Ψ h _))
    (((hr δ Ψ (hδ.trans (min_le_right _ _)) hδs hΨ).add
      (hlast.trans (.of_le (b := fun _ => A+B) ?_))).add (.of_le ?_))
  · filter_upwards [ha,hb] with i hi hj
    simp only [Medium.read,List.map_append,List.map_cons,List.map_nil] at hi hj
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ),ENNReal.ofReal_one,one_mul]
    exact add_le_add hi hj
  · exact hd.mono fun i hi => mul_le_mul_right hi _

/-- The local distance is controlled by the mean square for one larger start window. -/
theorem Local.miss_control (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hκ : Window κ₁ ρ) (hl : Windows l ρ)
    (hh : Window h ρ) (hle : ∀ x, κ₁ x ≤ κ₂ x) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ε₁ : ℝ≥0∞, ε₁ ≠ 0 ∧ ∀ Ψ,
      (∀ᶠ i in 𝒰, (M i).spread ((M i).spot κ₂) Ψ h (ENNReal.ofReal α) ≤ ε₁) →
      Below 𝒰 (fun i => (M i).miss ((M i).spot κ₁) (l.map (M i).mark) Ψ h (ENNReal.ofReal α))
        fun _ => ε := by
  obtain ⟨D,hD,hd⟩ := (H.start κ₁ hκ).total (hl.append hl) hh
  set e := min (ε/(D+1)) 1
  have he : e ≠ 0 := (lt_min (ENNReal.div_pos hε (by simp [hD])) one_pos).ne'
  refine ⟨e*e,mul_ne_zero he he,fun Ψ hs => .of_le ?_⟩
  filter_upwards [miss_small (σ := fun i => (M i).spot κ₁) (L := fun i => l.map (M i).mark) he
    (min_lt_of_right_lt ENNReal.one_lt_top).ne
    (hs.mono fun i hi => ((M i).spread_mono hle Ψ h _).trans hi)
    (hd.mono fun i hi => by rwa [← List.map_append])] with i hi
  refine hi.trans ((mul_le_mul_left (min_le_left _ _) _).trans ?_)
  exact (ENNReal.div_mul_cancel (by simp) (by simp [hD])).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
