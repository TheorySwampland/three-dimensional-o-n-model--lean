module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Launch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Uniform
import Mathlib.Tactic.Linarith

/-! The horizontal opening bound follows from either a logarithmic
strip estimate or qualitative vanishing for each fixed test. The
constants of the refinement are chosen before either initial bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

variable {F : ℝ → ℝ → ℝ → ℝ} {κ ν : ℝ}

private theorem bound_of (hk : 1/8 ≤ κ) (hκ : κ < 1) (ho : Ordered F)
    (hr : Rule F κ) {ε : ℝ} (hε : 0 < ε)
    (hi : ∀ c C D q₀ : ℝ, 0 < c → c ≤ 1 → 0 ≤ C → 0 ≤ D → 0 < q₀ → q₀ ≤ ε →
      2*q₀ ≤ c → Expansion F κ c C D q₀ → Start F q₀) :
    ∃ t K : ℝ, 0 < t ∧ 0 ≤ K ∧ Sharp F κ t K := by
  obtain ⟨c,C,δ,hc,hu,hC,hδ,he⟩ := hr
  obtain ⟨q₀,hq,hl,hqc,h⟩ := uniform hk hκ hc hu hC (lt_min hδ hε)
  obtain ⟨D,hD,hd⟩ := he q₀ hq (hl.trans (min_le_left _ _))
  obtain ⟨t,K,ht,hK,ha⟩ := h D hD
  exact ⟨t,K,ht,hK,ha F ho hd (hi c C D q₀ hc hu hC hD hq
    (hl.trans (min_le_right _ _)) hqc hd)⟩

theorem sharp_log (hk : 1/8 ≤ κ) (hκ : κ < 1) (ho : Ordered F)
    (hr : Rule F κ) (hl : LogBound F) :
    ∃ t K : ℝ, 0 < t ∧ 0 ≤ K ∧ Sharp F κ t K := by
  obtain ⟨A,δ,hA,hδ,ha⟩ := hl
  refine bound_of hk hκ ho hr hδ ?_
  intro c _ _ q₀ _ hu _ _ _ hq hqc _
  exact log_prior (G := fun r q => F r (r/8) (q*r)) (q₀ := q₀) hA
    (fun r q hp hr hl => ha r q hp hr (hl.trans hq)) (by linarith only [hu,hqc])

theorem sharp_tail (hk : 1/8 ≤ κ) (hκ : κ < 1) (ho : Ordered F)
    (hr : Rule F κ) (hs : ∃ δ : ℝ, 0 < δ ∧ ∀ q₀ : ℝ, 0 < q₀ → q₀ ≤ δ → Seam F q₀)
    (hv : Vanish F) :
    ∃ t K : ℝ, 0 < t ∧ 0 ≤ K ∧ Sharp F κ t K := by
  obtain ⟨δ,hδ,ha⟩ := hs
  refine bound_of hk hκ ho hr hδ ?_
  intro c C D q₀ hc hu hC hD hq hl hqc he
  exact launch hk hc hu hC hD hq hqc ho he (ha q₀ hq hl) hv

theorem bound_log (hk : 1/8 ≤ κ) (hκ : κ < 1) (ho : Ordered F)
    (hr : Rule F κ) (hl : LogBound F) (hν : ν < 1) : Power F κ ν := by
  obtain ⟨_,_,ht,hK,h⟩ := sharp_log hk hκ ho hr hl
  exact h.power ht hK hν

theorem bound_tail (hk : 1/8 ≤ κ) (hκ : κ < 1) (ho : Ordered F)
    (hr : Rule F κ) (hs : ∃ δ : ℝ, 0 < δ ∧ ∀ q₀ : ℝ, 0 < q₀ → q₀ ≤ δ → Seam F q₀)
    (hv : Vanish F) (hν : ν < 1) : Power F κ ν := by
  obtain ⟨_,_,ht,hK,h⟩ := sharp_tail hk hκ ho hr hs hv
  exact h.power ht hK hν

/-- The same estimate holds for narrower tests. -/
theorem Power.narrow {w : ℝ} (h : Power F κ ν) (ho : Ordered F)
    (hw : 0 < w) (hl : w ≤ κ) (hκ : κ ≤ 1) : Power F w ν := by
  obtain ⟨q₀,K,hq,hK,hb⟩ := h
  refine ⟨min q₀ 1,K,lt_min hq zero_lt_one,hK,fun r e hr he ht => ?_⟩
  have ha : e ≤ q₀*r := ht.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have hh : e ≤ r := ht.trans (mul_le_of_le_one_left hr.le (min_le_right _ _))
  exact (ho r (w*r) (κ*r) e e hr (mul_pos hw hr)
    (mul_le_mul_of_nonneg_right hl hr.le) (mul_le_of_le_one_left hr.le hκ)
    he le_rfl hh).trans (hb r e hr he ha)

/-- For a family with a common expansion rule, the exponent, threshold
and coefficient are simultaneous. The seam and convergence to zero
are only required for each individual member of the family. -/
theorem uniform_tail {ι : Type*} {f : ι → ℝ → ℝ → ℝ → ℝ} {c C δ : ℝ}
    (hk : 1/8 ≤ κ) (hκ : κ < 1) (hc : 0 < c) (hu : c ≤ 1)
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (ho : ∀ i, Ordered (f i))
    (he : ∀ q₀ : ℝ, 0 < q₀ → q₀ ≤ δ → ∃ D : ℝ, 0 ≤ D ∧
      ∀ i, Expansion (f i) κ c C D q₀)
    (hs : ∀ i, ∀ q₀ : ℝ, 0 < q₀ → q₀ ≤ δ → Seam (f i) q₀)
    (hv : ∀ i, Vanish (f i)) (hν : ν < 1) :
    ∃ t K : ℝ, 0 < t ∧ 0 ≤ K ∧ ∀ i, ∀ r h : ℝ, 0 < r → 0 < h → h ≤ t*r →
      f i r (κ*r) h ≤ K*(h/r)^ν := by
  obtain ⟨q₀,hq,hl,hqc,ha⟩ := uniform hk hκ hc hu hC hδ
  obtain ⟨D,hD,hd⟩ := he q₀ hq hl
  obtain ⟨t,K,ht,hK,h⟩ := ha D hD
  obtain ⟨u,M,hp,hM,hm⟩ := sharp_power (κ := κ) ht hK hν
  exact ⟨u,M,hp,hM,fun i => hm (f i) (h (f i) (ho i) (hd i)
    (launch hk hc hu hC hD hq hqc (ho i) (hd i) (hs i q₀ hq hl) (hv i)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
