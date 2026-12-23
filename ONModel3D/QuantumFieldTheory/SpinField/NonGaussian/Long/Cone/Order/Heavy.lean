module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Dominate

/-! The sites with a large leg from the start weight have a small relative volume. Hence their marked time is small, and at the other sites the weak end is dominated with a fixed constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

namespace Medium
variable (M : Medium) {σ : M.I → ℝ≥0∞} {κ φ : Space → ℝ} {s ρ : ℝ} {K : ℝ≥0∞}

theorem read_pull (σ : M.I → ℝ≥0∞) {f : Space → ℝ} (hf : ∀ x, 0 ≤ f x) : M.read σ [] f =
    ∑ y, ENNReal.ofReal (f (M.place y) / M.volume) * M.pull σ y := by
  have h (a : M.I) : mass M.graph (Pi.single a 1) [] (leg M.graph (M.raw f)) M.q =
      leg M.graph (M.raw f) a M.q := by
    rw [mass,start,Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun z _ hz => by
      rw [Pi.single_eq_of_ne hz,zero_mul],Pi.single_eq_same,one_mul,walk_nil]
    exact ENNReal.mul_div_cancel_right (Z_pos M.graph M.q).ne' (Z_top M.graph M.q)
  rw [read,List.map_nil,load,mass_start]
  simp only [h,raw_leg,pull,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_mul (div_nonneg (hf _) M.volume_pos.le),mul_left_comm]

theorem read_drag (σ : M.I → ℝ≥0∞) (hφ : ∀ x, 0 ≤ φ x) (hκ : ∀ x, 0 ≤ κ x) : M.read σ [φ] κ =
    ∑ y, ENNReal.ofReal (φ (M.place y) / M.volume) * M.drag σ κ y := by
  have h (a : M.I) : mass M.graph (Pi.single a 1) []
      (fun u r => ∑ y, M.mark φ y * beat M.graph (M.raw κ) u y r) M.q =
        ∑ y, M.mark φ y * beat M.graph (M.raw κ) a y M.q := by
    rw [mass,start,Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun z _ hz => by
      rw [Pi.single_eq_of_ne hz,zero_mul],Pi.single_eq_same,one_mul,walk_nil]
    exact ENNReal.mul_div_cancel_right (Z_pos M.graph M.q).ne' (Z_top M.graph M.q)
  have he := load_append M.graph (σ := σ) (τ := M.raw κ) M.nonneg [] (M.mark φ)
  rw [read,List.map_cons,List.map_nil,show [M.mark φ] = [] ++ [M.mark φ] from rfl,he,mass_start]
  simp only [h,drag,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
  rw [M.mark_beat M.nonneg hκ hφ,ENNReal.ofReal_mul (div_nonneg (hφ _) M.volume_pos.le),
    mul_left_comm]

theorem size_heavy (hκ : ∀ x, 0 ≤ κ x) (hs : s < ρ) (h₀ : K ≠ 0) (h₁ : K ≠ ⊤) :
    M.size (M.heavy σ κ s K) ≤ K⁻¹ * (M.read σ [] (cut s ρ) + M.read σ [cut s ρ] κ) := by
  rw [M.read_pull σ (cut_nonneg s ρ),M.read_drag σ (cut_nonneg s ρ) hκ,← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ M.heavy σ κ s K
  · rw [Set.indicator_of_mem hy,cut_one hs hy.1,← mul_add,mul_left_comm]
    refine le_mul_of_one_le_right' ?_
    have hk : K ≤ M.pull σ y + M.drag σ κ y := by
      rcases hy.2 with h | h
      · exact h.le.trans le_self_add
      · exact h.le.trans le_add_self
    calc (1:ℝ≥0∞) = K⁻¹ * K := (ENNReal.inv_mul_cancel h₀ h₁).symm
      _ ≤ _ := mul_le_mul_right hk _
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

end Medium

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f κ φ : Space → ℝ}
  {α s ρ : ℝ} {l : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞}

/-- The relative volume of the heavy sites vanishes with the level K. -/
theorem Start.heavy_small (hσ : Start 𝒰 M ρ σ) (hκ : Window κ ρ) (hs : s < ρ) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) : ∃ K₀ : ℝ≥0∞, K₀ ≠ ⊤ ∧ ∀ K, K₀ ≤ K → K ≠ ⊤ → ∀ᶠ i in 𝒰,
      (M i).size ((M i).heavy (σ i) κ s K) ≤ δ := by
  have hc := cut_window hs
  obtain ⟨A,hA,ha⟩ := hσ.bounded [] (cut s ρ) .nil hc
  obtain ⟨B,hB,hb⟩ := hσ.bounded [cut s ρ] κ (.single hc) hκ
  have hm : min δ 1 ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hδ) one_pos).ne'
  refine ⟨(A+B)/min δ 1 + 1,ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by simp [hA,hB]) hm,
    ENNReal.one_ne_top⟩,fun K hK ht => ?_⟩
  have hK₀ : K ≠ 0 := (one_pos.trans_le (le_add_self.trans hK)).ne'
  filter_upwards [ha,hb] with i h₁ h₂
  calc (M i).size ((M i).heavy (σ i) κ s K) ≤ K⁻¹ * (A+B) :=
        ((M i).size_heavy hκ.nonneg hs hK₀ ht).trans (mul_le_mul_right (add_le_add h₁ h₂) _)
    _ = (A+B)/K := (ENNReal.div_eq_inv_mul ..).symm
    _ ≤ min δ 1 := by
      rw [ENNReal.div_le_iff hK₀ ht,mul_comm (min δ 1)]
      have h := (le_self_add (a := (A+B)/min δ 1) (b := 1)).trans hK
      rwa [ENNReal.div_le_iff hm (min_lt_of_right_lt ENNReal.one_lt_top).ne] at h
    _ ≤ δ := min_le_left _ _

/-- Chains with a first mark at a heavy site are rare. -/
theorem Start.dark_small (hσ : Start 𝒰 M ρ σ) (hκ : Window κ ρ) (hs : s < ρ) (hl : Windows l ρ)
    (hφ : Window φ ρ) (hf : Window f ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K₀ : ℝ≥0∞, K₀ ≠ ⊤ ∧ ∀ K, K₀ ≤ K → K ≠ ⊤ → ∀ᶠ i in 𝒰,
      (M i).tell (σ i) ((M i).dark (σ i) κ s K φ :: l.map (M i).mark) f ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := hσ.fixed_behind hl.reverse hφ hf hε
  obtain ⟨K₀,hK₀,hk⟩ := hσ.heavy_small hκ hs hδ
  refine ⟨K₀,hK₀,fun K hK ht => ?_⟩
  filter_upwards [hd,hk K hK ht] with i h₁ h₂
  rw [Medium.tell,load_reverse _ (M i).nonneg,List.reverse_cons,← List.map_reverse]
  exact h₁ _ (fun y hy => hy.1.trans hs.le) h₂

/-- At the other sites the weak end is dominated with a fixed constant. -/
theorem Base.light_near (hκ : Base κ ρ) (hG : Regular G) (hs : s ≤ ρ) :
    ∃ (η : ℝ) (C : ℝ≥0∞), 0 < η ∧ C ≠ ⊤ ∧ ∀ (φ) (_ : Window φ s) (M : Medium) (σ : M.I → ℝ≥0∞)
      (K : ℝ≥0∞) (r u y), 0 ≤ r → r ≤ M.q → y ∉ M.far G α ρ η κ κ r →
        M.light σ κ s K φ y * beat M.graph σ u y r ≤ C * K *
          (M.mark φ y * beat M.graph (M.spot κ) u y r +
            M.spot φ y * ENNReal.ofReal (response M.graph r u y)) := by
  obtain ⟨c,hc,hcl⟩ := hG.pot_lower hκ.window hκ.mass ρ
  refine ⟨c/2,ENNReal.ofReal (2/c),half_pos hc,ENNReal.ofReal_ne_top,fun φ hφ M σ K r u y hr hq hy => ?_⟩
  by_cases hh : y ∈ M.heavy σ κ s K
  · rw [Medium.light,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hh),zero_mul]
    exact zero_le
  by_cases hz : s < ‖M.place y‖
  · rw [Medium.light,Set.indicator_of_mem hh,Medium.mark,hφ.outside _ hz,zero_div,
      ENNReal.ofReal_zero,zero_mul]
    exact zero_le
  have hy' := not_lt.mp hz
  have hon : c/2 ≤ M.one κ r y := by
    have h₁ := (abs_le.mp (M.close_near (G := G) (α := α) (hy'.trans hs) hy).base).1
    linarith only [h₁,hcl _ (hy'.trans hs)]
  have hh' : M.pull σ y ≤ K ∧ M.drag σ κ y ≤ K := by
    have h : ¬(K < M.pull σ y ∨ K < M.drag σ κ y) := fun h => hh ⟨hy',h⟩
    simpa only [not_or,not_lt] using h
  have hd := M.beat_dominate (σ := σ) hr hq hκ.window.nonneg hφ.nonneg ((half_pos hc).trans_le hon) u
  rw [Medium.light,Set.indicator_of_mem hh]
  refine hd.trans ?_
  rw [mul_assoc]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [div_le_div_iff₀ ((half_pos hc).trans_le hon) hc]
    linarith only [hon]
  · rw [mul_add]
    exact add_le_add (mul_le_mul_left hh'.1 _) (mul_le_mul_left hh'.2 _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
