module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Center.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The strip left unpaid by the central displacement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}
variable {s t : ℝ} {j : Side}

namespace Center

theorem present (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (hz : z ∈ home r l)
    (h : |z.re| < 8/5*s*r ∨ 16/5*s*r ≤ |z.re| ∨ z.im < r-32*s^2*r) :
    z ∈ first r l s := by
  have hi : 0 < z.im := hz.1.2
  have hh := mul_pos (sq_pos_of_pos hs) hr
  have hy : z.im < r := (Complex.im_le_norm _).trans_lt (disk.mp hz.2)
  have hk : z ∈ ends r (s^2/4) → z ∈ (board r s).band := by
    intro he
    have hx := end_range hr hs hu he
    have hv : r-s^2/4*r < |z.im| := he.2
    rw [abs_of_pos hi] at hv
    exact narrow hr hs hu hx (by linarith only [hv,hh]) (by linarith only [hy,hh])
  by_cases hp : z ∈ (board r s).zone
  · refine Or.inr ⟨hp,fun he => ?_⟩
    have ht : 0 ≤ z.im - (r-32*s^2*r) := he.1.2
    rcases h with hx | hx | hx
    · exact he.2 (narrow hr hs hu hx (by linarith only [ht]) (by linarith only [hy,hh]))
    · exact hx.not_gt (near_iff.mp hp).1
    linarith only [ht,hx]
  exact Or.inl ⟨⟨hz,fun he => hp (hk he).1⟩,hp⟩

theorem overhang (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (hz : z ∈ patch r l) (hx : |z.re| < 8/5*s*r) (hy : z.im < r+64*s^2*r) :
    z ∈ first r l s := by
  rcases le_or_gt (r-32*s^2*r) z.im with hv|hv
  · have hn := narrow hr hs hu hx hv hy.le
    exact Or.inr ⟨hn.1,fun he => he.2 hn⟩
  have hd : z ∈ D r := by
    rw [disk]
    apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have h₁ := sq_lt_sq' (abs_lt.mp hx).1 (abs_lt.mp hx).2
    have h₂ := mul_lt_mul_of_pos_right hv hr
    have he : z.im < r := by linarith only [hv,mul_pos (sq_pos_of_pos hs) hr]
    linarith only [h₁,h₂,mul_lt_mul_of_pos_right he (show 0 < z.im from hz.2),sq_nonneg (s*r)]
  exact present hr hs hu ⟨hz,hd⟩ (Or.inl hx)

theorem lost (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (hz : z ∈ home r l \ first r l s) :
    8/5*s*r ≤ |z.re| ∧ |z.re| < 16/5*s*r ∧ r-32*s^2*r ≤ z.im := by
  have h := mt (present hr hs hu hz.1) hz.2
  simpa only [not_or,not_lt,not_le] using h

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
