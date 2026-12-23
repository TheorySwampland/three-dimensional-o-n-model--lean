module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Vanish
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Lower

/-! Exchange of the terminal window. After any prefix the last mark before the window f is the last mark before the window κ, with the ratio of the two potentials as an additional weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h k κ φ : Space → ℝ} {α ρ η : ℝ}
  {l m : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞}

/-- The mark φ after the terminal window f is replaced by κ. -/
def trade (G κ f φ : Space → ℝ) (x : Space) : ℝ := φ x * (pot G f x / pot G κ x)

/-- A window of positive mass which serves as the common terminal window. -/
structure Base (κ : Space → ℝ) (ρ : ℝ) : Prop where
  window : Window κ ρ
  mass : 0 < ∫ x, κ x

theorem Base.pot_pos (hκ : Base κ ρ) (hG : Regular G) (x : Space) : 0 < pot G κ x := by
  obtain ⟨c,hc,h⟩ := hG.pot_lower hκ.window hκ.mass ‖x‖
  exact hc.trans_le (h x le_rfl)

theorem Base.trade_window (hκ : Base κ ρ) (hG : Regular G) (hφ : Window φ ρ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) : Window (trade G κ f φ) ρ :=
  Window.mul hφ ((hG.pot_continuous hf hc).div (hG.pot_continuous hκ.window.continuous
    (Window.compact hκ.window)) fun x => (hκ.pot_pos hG x).ne')
    fun x => div_nonneg (hG.pot_nonneg hn x) (hκ.pot_pos hG x).le

private theorem small_root {C c e : ℝ} (hC : 0 < C) (hc : 0 < c) (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ c/2 ∧ C * Real.sqrt η ≤ e := by
  refine ⟨min (min 1 (c/2)) ((e/C)^2),by positivity,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),?_⟩
  have h := Real.sqrt_le_sqrt (min_le_right (min 1 (c/2)) ((e/C)^2))
  rw [Real.sqrt_sq (by positivity)] at h
  calc C * _ ≤ C * (e/C) := by gcongr
    _ = e := by field_simp

/-- Away from the far sites the last marks before the two windows are proportional. -/
theorem Base.near (hκ : Base κ ρ) (hG : Regular G) (hα : 0 ≤ α) (hφ : Window φ ρ)
    (hf : Window f ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ η : ℝ, 0 < η ∧ ∀ M : Medium,
      ∀ r u y, 0 ≤ r → y ∉ M.far G α ρ η κ f r →
        M.mark φ y * beat M.graph (M.raw f) u y r ≤
          M.mark (trade G κ f φ) y * beat M.graph (M.raw κ) u y r +
            ε * (M.mark φ y * beat M.graph (M.raw κ) u y r +
              M.raw φ y * ENNReal.ofReal (response M.graph r u y)) ∧
        M.mark (trade G κ f φ) y * beat M.graph (M.raw κ) u y r ≤
          M.mark φ y * beat M.graph (M.raw f) u y r +
            ε * (M.mark φ y * beat M.graph (M.raw κ) u y r +
              M.raw φ y * ENNReal.ofReal (response M.graph r u y)) := by
  obtain ⟨c,hc,hcl⟩ := hG.pot_lower hκ.window hκ.mass ρ
  obtain ⟨A,hA,ha⟩ := hG.pot_bounded hκ.window.continuous (Window.compact hκ.window) ρ
  obtain ⟨B,hB,hb⟩ := hG.pot_bounded hf.continuous (Window.compact hf) ρ
  set K := max 1 (max α (max A B))
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  set C := 4/c^2*(11*K^3+4*K^2/c)
  have hC : 0 < C := by positivity
  set e := (min ε 1).toReal
  have hm : min ε 1 ≠ ⊤ := (min_lt_of_right_lt ENNReal.one_lt_top).ne
  have he : 0 < e := ENNReal.toReal_pos (lt_min (pos_iff_ne_zero.mpr hε) one_pos).ne' hm
  have hee : ENNReal.ofReal e ≤ ε := (ENNReal.ofReal_toReal hm).le.trans (min_le_left _ _)
  obtain ⟨η,hη,h₁,h₂,h₃⟩ := small_root hC hc he
  refine ⟨η,hη,fun M r u y hr hy => ?_⟩
  have hV := M.volume_pos
  have hw := hκ.trade_window hG hφ hf.continuous (Window.compact hf) hf.nonneg
  have hX := M.ahead_nonneg hr hf.nonneg u y
  have hY := M.ahead_nonneg hr hκ.window.nonneg u y
  have hE := M.reach_nonneg r u y
  have hres : M.raw φ y * ENNReal.ofReal (response M.graph r u y) =
      ENNReal.ofReal (φ (M.place y) / M.volume * M.reach r u y) := by
    rw [Medium.raw,← ENNReal.ofReal_mul (hφ.nonneg _),Medium.reach]
    congr 1
    field_simp
  have hp := hφ.nonneg (M.place y)
  have hpv : 0 ≤ φ (M.place y) / M.volume := div_nonneg hp hV.le
  have hkey : φ (M.place y) = 0 ∨ |M.ahead f r u y -
      pot G f (M.place y) / pot G κ (M.place y) * M.ahead κ r u y| ≤
        e * (M.ahead κ r u y + M.reach r u y) := by
    by_cases hz : ρ < ‖M.place y‖
    · exact .inl (hφ.outside _ hz)
    · right
      have hy' := not_lt.mp hz
      have hcl' := M.close_near (G := G) (α := α) hy' hy
      have hon : 0 < M.one κ r y := by
        have := (abs_le.mp hcl'.base).1
        linarith only [this,hcl _ hy',h₂,hc]
      refine (close_swap hc hK hα ((le_max_left _ _).trans (le_max_right _ _)) (hcl _ hy')
        ((ha _ hy').trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
        (hG.pot_nonneg hf.nonneg _)
        ((hb _ hy').trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
        hη.le h₁ h₂ hcl' hY hE (M.exchange hr hκ.window.nonneg hon f u)).trans ?_
      exact mul_le_mul_of_nonneg_right h₃ (add_nonneg hY hE)
  have hr₁ : φ (M.place y) / M.volume * |M.ahead f r u y -
      pot G f (M.place y) / pot G κ (M.place y) * M.ahead κ r u y| ≤
        e * (φ (M.place y) / M.volume * M.ahead κ r u y + φ (M.place y) / M.volume * M.reach r u y) := by
    rcases hkey with h | h
    · simp only [h,zero_div,zero_mul,add_zero,mul_zero,le_refl]
    · refine (mul_le_mul_of_nonneg_left h hpv).trans_eq ?_
      ring
  have hR : ENNReal.ofReal (e * (φ (M.place y) / M.volume * M.ahead κ r u y +
      φ (M.place y) / M.volume * M.reach r u y)) ≤
        ε * (ENNReal.ofReal (φ (M.place y) / M.volume * M.ahead κ r u y) +
          ENNReal.ofReal (φ (M.place y) / M.volume * M.reach r u y)) := by
    rw [ENNReal.ofReal_mul he.le,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul_left hee _
  rw [hres,M.mark_beat hr hf.nonneg hφ.nonneg,M.mark_beat hr hκ.window.nonneg hφ.nonneg,
    M.mark_beat hr hκ.window.nonneg hw.nonneg]
  have ht : trade G κ f φ (M.place y) / M.volume * M.ahead κ r u y =
      φ (M.place y) / M.volume * (pot G f (M.place y) / pot G κ (M.place y) * M.ahead κ r u y) := by
    unfold trade
    ring
  have hn : 0 ≤ φ (M.place y) / M.volume *
      (pot G f (M.place y) / pot G κ (M.place y) * M.ahead κ r u y) :=
    ht ▸ mul_nonneg (div_nonneg (hw.nonneg _) hV.le) hY
  have hs := abs_le.mp (le_refl |M.ahead f r u y -
      pot G f (M.place y) / pot G κ (M.place y) * M.ahead κ r u y|)
  rw [ht]
  constructor
  · refine le_trans ?_ (add_le_add_right hR _)
    rw [← ENNReal.ofReal_add hn (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hs.2 hpv
    linarith only [this,hr₁]
  · refine le_trans ?_ (add_le_add_right hR _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hs.1 hpv
    linarith only [this,hr₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
