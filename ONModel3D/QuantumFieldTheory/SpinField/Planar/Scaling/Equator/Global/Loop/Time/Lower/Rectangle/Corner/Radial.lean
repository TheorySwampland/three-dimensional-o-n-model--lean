module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Corner.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rapidity.Overlap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Two radii and a centered disk lie in a compact overlap of the ordered tubes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open Filter Set Metric
open scoped Topology
open Sharp.Rapidity (shared)

private theorem shared_boundary {a b r : ℝ} {ζ : ℂ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hr' : r < 1) (hζ : ‖ζ‖ ≤ 1) (heq : A a b r ζ = B a b r ζ) :
    shared 1 (z a r ζ) (w b r ζ) := by
  obtain ⟨hz, hw, hmax⟩ := interior_pos ha hb hr.le hr' hζ
  have hA : 0 < A a b r ζ := by simpa only [heq, max_self] using hmax
  have hB : 0 < B a b r ζ := heq ▸ hA
  simp only [shared, one_mul]
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) hz.le).mp
    rw [sq_abs]
    exact sub_pos.mp hA
  · apply (sq_lt_sq₀ (abs_nonneg _) hw.le).mp
    rw [sq_abs]
    exact sub_pos.mp hB

private theorem shared_segment {a b r q x : ℝ} {ζ : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc 0 1)
    (h : shared q (z a r ζ) (w b r ζ)) :
    shared q (z a r ((x : ℂ) * ζ)) (w b r ((x : ℂ) * ζ)) := by
  rcases hx.1.eq_or_lt with hx₀ | hx₀
  · subst x
    simp [shared, z, w, ha, hb]
  have hre : ((x : ℂ) * ζ).re = x * ζ.re := by simp [Complex.mul_re]
  have him : ((x : ℂ) * ζ).im = x * ζ.im := by simp [Complex.mul_im]
  have hz : (z a r ((x : ℂ) * ζ)).re = (1 - x) * a + x * (z a r ζ).re := by
    simp only [z_re, hre]
    ring
  have hw : (w b r ((x : ℂ) * ζ)).re = (1 - x) * b + x * (w b r ζ).re := by
    simp only [w_re, hre]
    ring
  have hzi : (z a r ((x : ℂ) * ζ)).im = x * (z a r ζ).im := by
    simp only [z_im, him]
    ring
  have hwi : (w b r ((x : ℂ) * ζ)).im = x * (w b r ζ).im := by
    simp only [w_im, him]
    ring
  unfold shared at h ⊢
  constructor
  · rw [hz, hwi, abs_mul, abs_of_pos hx₀, mul_left_comm q x]
    exact (mul_lt_mul_of_pos_left h.1 hx₀).trans_le
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hx.2) ha.le))
  · rw [hw, hzi, abs_mul, abs_of_pos hx₀, mul_left_comm q x]
    exact (mul_lt_mul_of_pos_left h.2 hx₀).trans_le
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hx.2) hb.le))

theorem radial {a b r θ p : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (hp : 1 < p)
    (hθ : A a b r (circle θ) = B a b r (circle θ))
    (hθ' : A a b r (circle (-θ)) = B a b r (circle (-θ))) :
    ∃ q ρ : ℝ, 1 < q ∧ q ≤ p ∧ 0 < ρ ∧ ρ < 1 ∧
      ∃ K : Set (ℂ × ℂ), IsCompact K ∧ (∀ u ∈ K, shared q u.1 u.2) ∧
        (∀ ζ : ℂ, ‖ζ‖ ≤ ρ → (z a r ζ, w b r ζ) ∈ K) ∧
        (∀ x ∈ Icc ρ 1, ∀ t ∈ ({-θ, θ} : Set ℝ),
          (z a r ((x : ℂ) * circle t), w b r ((x : ℂ) * circle t)) ∈ K) := by
  let S (t : ℝ) : Set ℝ := {q | shared q (z a r (circle t)) (w b r (circle t))}
  have ho (t : ℝ) : IsOpen (S t) :=
    (isOpen_lt (continuous_id.mul continuous_const) continuous_const).inter
      (isOpen_lt (continuous_id.mul continuous_const) continuous_const)
  have hplus : ∀ᶠ q in 𝓝[>] (1 : ℝ), q ∈ S θ :=
    mem_nhdsWithin_of_mem_nhds ((ho θ).mem_nhds
      (shared_boundary ha hb hr hr' (circle_norm θ).le hθ))
  have hminus : ∀ᶠ q in 𝓝[>] (1 : ℝ), q ∈ S (-θ) :=
    mem_nhdsWithin_of_mem_nhds ((ho (-θ)).mem_nhds
      (shared_boundary ha hb hr hr' (circle_norm (-θ)).le hθ'))
  have hnear : ∀ᶠ q in 𝓝[>] (1 : ℝ), q ∈ Ioo 1 p := Ioo_mem_nhdsGT hp
  obtain ⟨q, hq, hqPos, hqNeg⟩ := (hnear.and (hplus.and hminus)).exists
  let U : Set ℂ := {ζ | shared q (z a r ζ) (w b r ζ)}
  have hZ : Continuous (z a r) := by unfold z; fun_prop
  have hW : Continuous (w b r) := by unfold w; fun_prop
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const.mul (Complex.continuous_im.comp hW).abs)
      (Complex.continuous_re.comp hZ)).inter
        (isOpen_lt (continuous_const.mul (Complex.continuous_im.comp hZ).abs)
          (Complex.continuous_re.comp hW))
  have h0 : (0 : ℂ) ∈ U := by simp [U, shared, z, w, ha, hb]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let ρ := min (ε / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (half_pos hε) (half_pos one_pos)
  have hρ₁ : ρ < 1 := (min_le_right _ _).trans_lt (half_lt_self one_pos)
  have hsmall : closedBall (0 : ℂ) ρ ⊆ U :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hball
  let Φ (ζ : ℂ) : ℂ × ℂ := (z a r ζ, w b r ζ)
  let Ψ (v : ℝ × ℝ) : ℂ × ℂ := Φ ((v.1 : ℂ) * circle v.2)
  let K₁ := Φ '' closedBall (0 : ℂ) ρ
  let K₂ := Ψ '' (Icc ρ 1 ×ˢ ({-θ, θ} : Set ℝ))
  have hΦ : Continuous Φ := hZ.prodMk hW
  have hc : Continuous circle := by unfold circle; fun_prop
  have hΨ : Continuous Ψ := hΦ.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
    (hc.comp continuous_snd))
  have hK₁ : IsCompact K₁ := (isCompact_closedBall _ _).image hΦ
  have hK₂ : IsCompact K₂ :=
    (isCompact_Icc.prod (isCompact_singleton.insert _)).image hΨ
  refine ⟨q, ρ, hq.1, hq.2.le, hρ, hρ₁, K₁ ∪ K₂, hK₁.union hK₂, ?_, ?_, ?_⟩
  · rintro _ (⟨ζ, hζ, rfl⟩ | ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩)
    · exact hsmall hζ
    · have hx' : x ∈ Icc 0 1 := ⟨hρ.le.trans hx.1, hx.2⟩
      apply shared_segment ha hb hx'
      have ht' : t = -θ ∨ t = θ := by simpa only [mem_insert_iff, mem_singleton_iff] using ht
      rcases ht' with rfl | rfl
      · exact hqNeg
      · exact hqPos
  · intro ζ hζ
    exact Or.inl ⟨ζ, mem_closedBall.mpr (by rwa [dist_zero_right]), rfl⟩
  · exact fun x hx t ht => Or.inr ⟨(x, t), ⟨hx, ht⟩, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
