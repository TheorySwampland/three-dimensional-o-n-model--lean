module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Combine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polarize at the scale of the normalized preparation error.
The two auxiliary vectors stay in a fixed annulus, even as the two
unit vectors coalesce. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Mix (direction norm_direction direction_unit direction_smul)
open Corner.Mix (Admissible reading_unit reading_mono reading_nonneg reading_smul Together)
open Form (Triple Domain conditional information)
open Blend (fee)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {x y z v Ω : H}
    {a b t r J K C : ℝ}

omit [CompleteSpace H] in
theorem admits (hx : ‖x‖ = 1) (hz : ‖z‖ ≤ 1)
    (ha : |a| = 2) (hb : |b| ≤ 1) :
    Admits x z ((a:ℂ) • x + (b:ℂ) • z) := by
  have h₁ : ‖(a:ℂ) • x‖ = 2 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,ha,hx,mul_one]
  have h₂ : ‖(b:ℂ) • z‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans hb
  refine ⟨?_,?_,a,b,by linarith only [ha],by linarith only [hb],rfl⟩
  · have hh := norm_sub_norm_le ((a:ℂ) • x) (-((b:ℂ) • z))
    rw [norm_neg,sub_neg_eq_add] at hh
    linarith only [h₁,h₂,hh]
  linarith only [h₁,h₂,norm_add_le ((a:ℂ) • x) ((b:ℂ) • z)]

omit [CompleteSpace H] in
theorem inputs (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ ≤ 1)
    (ht : 0 < t) (hu : t ≤ 1/2) (he : x-y = (t:ℂ) • z) :
    Admits x z x ∧ Admits x z y ∧ Admits x z ((1/4:ℂ) • z + (x+y)) ∧
      Admits x z ((1/4:ℂ) • z - (x+y)) := by
  have hy' : y = x - (t:ℂ) • z := by rw [← he,sub_sub_cancel]
  refine ⟨⟨hx.ge,by linarith only [hx],1,0,by norm_num,by norm_num,by simp⟩,
    ⟨hy.ge,by linarith only [hy],1,-t,by norm_num,?_,?_⟩,?_,?_⟩
  · rw [abs_neg,abs_of_pos ht]; linarith only [hu]
  · rw [hy',Complex.ofReal_one,Complex.ofReal_neg,one_smul,neg_smul,sub_eq_add_neg]
  · have h := admits hx hz (a := 2) (b := 1/4-t) (by norm_num)
      (abs_le.mpr ⟨by linarith only [hu],by linarith only [ht]⟩)
    rw [hy',show (1/4:ℂ) • z + (x + (x-(t:ℂ) • z)) =
      (((2:ℝ):ℂ) • x + ((↑(1/4-t:ℝ)):ℂ) • z) by push_cast; module]
    exact h
  have h := admits hx hz (a := -2) (b := 1/4+t) (by norm_num)
    (abs_le.mpr ⟨by linarith only [ht],by linarith only [hu]⟩)
  rw [hy',show (1/4:ℂ) • z - (x + (x-(t:ℂ) • z)) =
    (((-2:ℝ):ℂ) • x + ((↑(1/4+t:ℝ)):ℂ) • z) by push_cast; module]
  exact h

theorem scale (h : Domain D A B x Ω) (ht : 0 < t) : Domain D A B ((t:ℂ) • x) Ω := by
  refine ⟨h.relative.smul ht,fun hn => ?_⟩
  rw [direction_smul ht]
  exact h.charge (by intro he; simp [he] at hn)

theorem homogeneous (D A B : VonNeumannAlgebra H) (Ω x : H) (ht : 0 < t) :
    fee D A B Ω ((t:ℂ) • x) = t^2*fee D A B Ω x := by
  simp only [fee,conditional,information,reading_smul _ _ _ ht,direction_smul ht,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg ht.le,mul_pow]
  ring

variable [TopologicalSpace.SeparableSpace H]

theorem polar (a : Triple D A B) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ ≤ 1) (ht : 0 < t) (hu : t ≤ 1/2) (he : x-y = (t:ℂ) • z)
    (h : ∀ v, Admits x z v → Domain D A B v Ω ∧ |fee D A B Ω v| ≤ C) :
    |fee D A B Ω x - fee D A B Ω y| ≤ 2*C*t := by
  obtain ⟨hx',hy',hp,hq⟩ := inputs hx hy hz ht hu he
  obtain ⟨hp,hp'⟩ := h _ hp
  obtain ⟨hq,hq'⟩ := h _ hq
  have h₁ : 0 < 4*t := by positivity
  have h₂ : 0 < Real.sqrt (4*(4*t)) := by positivity
  have hh := Blend.exchange (join (join D A) B) x y h₁
  have hi : x-y = ((↑(4*t:ℝ)):ℂ) • ((1/4:ℂ) • z) := by
    rw [he,smul_smul,show ((↑(4*t:ℝ)):ℂ)*(1/4) = (t:ℂ) by push_cast; ring]
  rw [hi,← smul_add,← smul_sub] at hh
  have hf := a.sum hh hΩ (scale hp h₁) (scale (h _ hy').1 h₂)
    (scale hq h₁) (scale (h _ hx').1 h₂)
  unfold fee at hp' hq' ⊢
  have hm (v : H) {d : ℝ} (hd : 0 < d) := homogeneous D A B Ω v hd
  unfold fee at hm
  rw [hm _ h₁,hm _ h₂,hm _ h₁,hm _ h₂,Real.sq_sqrt (by positivity)] at hf
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ ht).mp <;>
    linarith only [hf,mul_le_mul_of_nonneg_left (abs_le.mp hp').1 (sq_nonneg t),
      mul_le_mul_of_nonneg_left (abs_le.mp hp').2 (sq_nonneg t),
      mul_le_mul_of_nonneg_left (abs_le.mp hq').1 (sq_nonneg t),
      mul_le_mul_of_nonneg_left (abs_le.mp hq').2 (sq_nonneg t)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual
