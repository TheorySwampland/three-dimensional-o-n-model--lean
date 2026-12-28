module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two logarithmic profiles are taken on a single interval of
lattice radii. A common tolerance covers both rounding and the fixed
comparison constants. All margins are independent of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

def epsilon (α : ℝ) := α^2 / 1000

def gap (α : ℝ) := α / 8

def margin (α : ℝ) := α^2 / 16

def slack (α h : ℝ) := α * h / 64

def step (J : ℕ) := 1 / (J : ℝ)

def d (α : ℝ) (D : ℝ → ℝ) := D 1 + epsilon α

def m (α : ℝ) (Q D : ℝ → ℝ) := d α D - Q 1 + epsilon α

def k (α : ℝ) (Q D : ℝ → ℝ) (x : ℝ) := 2 * D x - Q x - epsilon α * x

structure Increment (α τ : ℝ) (Q D : ℝ → ℝ) (x y : ℝ) : Prop where
  magnetic : (1 + α) * (y-x) - τ ≤ Q y - Q x
  relative : Q y - Q x + α * (y-x) - τ ≤ D y - D x
  harmonic : D y - D x ≤ (3/2 - α) * (y-x) + τ

structure Profile (α h : ℝ) (Q D : ℝ → ℝ) : Prop where
  pos : 0 < α
  small : α ≤ 1/8
  width : 0 < h
  fine : h ≤ epsilon α
  start : Q 0 = 0
  base : D 0 = 0
  bound : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 → Increment α (slack α h) Q D x y

variable {α h x y : ℝ} {Q D : ℝ → ℝ}

theorem epsilon_pos (ha : 0 < α) : 0 < epsilon α := by unfold epsilon; positivity

theorem gap_pos (ha : 0 < α) : 0 < gap α := by unfold gap; positivity

theorem margin_pos (ha : 0 < α) : 0 < margin α := by unfold margin; positivity

theorem epsilon_le (ha : 0 < α) (hs : α ≤ 1/8) : epsilon α ≤ α/8000 := by
  unfold epsilon
  linarith only [mul_le_mul_of_nonneg_left hs ha.le]

theorem step_exists {t : ℝ} (ht : 0 < t) : ∃ J : ℕ, 0 < step J ∧ step J ≤ t := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/t)
  have hp := (one_div_pos.mpr ht).trans hJ
  exact ⟨J,one_div_pos.mpr hp,(div_le_iff₀ hp).mpr ((div_lt_iff₀' ht).mp hJ).le⟩

namespace Profile

variable (a : Profile α h Q D)
include a

theorem tolerance : 0 < slack α h ∧ slack α h ≤ epsilon α := by
  unfold slack
  exact ⟨div_pos (mul_pos a.pos a.width) (by norm_num),by
    linarith only [mul_le_mul_of_nonneg_right a.small a.width.le, a.width, a.fine]⟩

theorem d_bound : 1 ≤ d α D ∧ d α D ≤ 3/2 - α/2 := by
  have b := a.bound le_rfl zero_le_one le_rfl
  have h₁ := b.magnetic
  have h₂ := b.relative
  have h₃ := b.harmonic
  rw [a.start] at h₁ h₂
  rw [a.base] at h₂ h₃
  unfold d
  constructor <;> linarith only [h₁,h₂,h₃,a.tolerance.2,epsilon_le a.pos a.small,a.pos]

theorem m_bound : α ≤ m α Q D ∧ m α Q D ≤ 1 := by
  have b := a.bound le_rfl zero_le_one le_rfl
  have h₁ := b.magnetic
  have h₂ := b.relative
  rw [a.start] at h₁ h₂
  rw [a.base] at h₂
  unfold m d
  constructor <;> linarith only [h₁,h₂,b.harmonic,a.base,a.tolerance.2,
    epsilon_pos a.pos,epsilon_le a.pos a.small,a.pos]

theorem k_zero : k α Q D 0 = 0 := by simp [k,a.base,a.start]

theorem k_terminal : d α D + α - 3 * epsilon α ≤ k α Q D 1 := by
  have h₁ := (a.bound le_rfl zero_le_one le_rfl).relative
  rw [a.start,a.base] at h₁
  unfold k d
  linarith only [h₁,a.tolerance.2]

theorem k_lower (hx : 0 ≤ x) (hy : x ≤ 1) :
    Q x + α * x - 2 * slack α h ≤ k α Q D x := by
  have hb := (a.bound le_rfl hx hy).relative
  rw [a.base,a.start] at hb
  unfold k
  linarith only [hb,mul_le_mul_of_nonneg_right
    (show epsilon α ≤ α by linarith only [epsilon_le a.pos a.small,a.pos]) hx]

theorem k_upper (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    k α Q D y - k α Q D x ≤ 2 * (y-x) + 3 * slack α h := by
  have b := a.bound hx hxy hy
  unfold k
  linarith only [b.harmonic,b.magnetic,mul_nonneg a.pos.le (sub_nonneg.mpr hxy),
    mul_nonneg (epsilon_pos a.pos).le (sub_nonneg.mpr hxy)]

theorem k_step (hx : 0 ≤ x) (hy : x+h ≤ 1) :
    h ≤ k α Q D (x+h) - k α Q D x ∧ k α Q D (x+h) - k α Q D x ≤ 3 * h := by
  have hxy := le_add_of_nonneg_right a.width.le (a := x)
  have b := a.bound hx hxy hy
  constructor
  · have hb := mul_le_mul_of_nonneg_right (epsilon_le a.pos a.small) a.width.le
    unfold k
    have h₁ := b.magnetic
    have h₂ := b.relative
    unfold slack at h₁ h₂
    linarith only [hb,h₁,h₂,mul_pos a.pos a.width]
  · have hb := a.k_upper hx hxy hy
    unfold slack at hb
    linarith only [hb,mul_le_mul_of_nonneg_right a.small a.width.le,a.width]

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
