module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Strong
import Mathlib.Tactic

/-! Project the selected shell to the periodic graph. The cost of
moving among representatives is independent of the cost of reaching
the first shell from its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry

open Finset
open PhaseDiagram.Decay.Radial (rad_eq_zero mem_box_iff)
open FixedCenter.Large.Spectrum (step)

variable {T : Type} [AddCommGroup T]

def values (p : Site →+ T) (M : T → T → ℝ) (i : T) (u : Site) : ℝ :=
  M (i+p u) (i+p u)

def position (H : ℕ) (p : Site →+ T) (M : T → T → ℝ) (i : T) : T :=
  i + p (rep H (values p M i))

def surface (H : ℕ) : ℝ := 2 * ((box (5*H)).card:ℝ)^2

theorem surface_nonneg (H : ℕ) : 0 ≤ surface H := by unfold surface; positivity

theorem position_step (H : ℕ) (p : Site →+ T) (M : T → T → ℝ) (i : T) (j : Fin 3) :
    position H p M (i + step p j) =
      i + p (Pi.single j 1 + rep H (fun u => values p M i (Pi.single j 1+u))) := by
  have he : values p M (i + step p j) = fun u => values p M i (Pi.single j 1+u) := by
    funext u
    simp only [values,step,map_add,add_assoc]
  rw [position,he,map_add,step,add_assoc]

variable [DecidableEq T]

theorem center_mem (p : Site →+ T) (i : T) (n : ℕ) :
    i ∈ (box n).image (fun u => i + p u) :=
  mem_image.mpr ⟨0,mem_box_iff.mpr (by rw [rad_eq_zero.mpr rfl]; exact Nat.zero_le _),by simp⟩

theorem inner_subset (p : Site →+ T) (i : T) (H : ℕ) (X : Site → ℝ) :
    (box (radius H X-1)).image (fun u => i + p u) ⊆
      (box (5*H)).image (fun u => i + p u) := by
  have hr := (mem_Icc.mp (radius_mem H X)).2
  refine image_mono _ ?_
  intro u hu
  rw [mem_box_iff] at hu ⊢
  omega

variable [Fintype T] {β h s : ℝ} {H : ℕ} {p : Site →+ T} {x : T → ℝ} {i : T}

local notation "m₀" => Sign.m (Sign.interaction β p) (fun _ => h) x
local notation "M₀" => Sign.M (Sign.interaction β p) (fun _ => h) x

variable (hβ : 0 < β) (hh : 0 < h) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hH : 0 < H) (hb : Sparse H
      (values p (Sign.M (Sign.interaction β p) (fun _ => h) x) i) (Real.exp (-s))) (w : T → ℝ)

include hβ hh hx hx'

theorem walk_cost {u v : Site}
    (hr : ∃ U ⊆ box (5*H), Sign.Route (fun a b => Adj a b ∧
      Real.exp (-s) ≤ values p M₀ i a ∧ Real.exp (-s) ≤ values p M₀ i b) u v U) :
    (w (i+p u) - w (i+p v))^2 ≤
      surface H * (Real.exp (2*s) * Route.energy h p m₀ M₀ w (5*H) i) := by
  obtain ⟨U,hU,hq⟩ := hr
  rw [surface,← mul_assoc]
  exact Route.strong hβ p hh hx hx' i (a := u) (b := v) (s := s) hU hq w

include hH hb

theorem jump (j : Fin 3) :
    (w (position H p M₀ i) - w (position H p M₀ (i + step p j)))^2 ≤
      surface H * (Real.exp (2*s) * Route.energy h p m₀ M₀ w (5*H) i) := by
  rw [position_step,position]
  exact walk_cost (p := p) (i := i) (s := s) (H := H) hβ hh hx hx' w
    (Sparse.neighbor (x := values p M₀ i) hb hH j)

theorem arrival {u : Site} (hy : u ∈ shell (radius H (values p M₀ i))) :
    (w (i+p u) - w (position H p M₀ i))^2 ≤
      surface H * (Real.exp (2*s) * Route.energy h p m₀ M₀ w (5*H) i) := by
  rw [position]
  exact walk_cost (p := p) (i := i) (s := s) (H := H) hβ hh hx hx' w
    (Sparse.reach (u := u) (x := values p M₀ i) hb hH hy)

theorem mass (hs : 0 ≤ s) :
    h * (w (position H p M₀ i))^2 ≤ Real.exp (2*s) * Route.energy h p m₀ M₀ w (5*H) i := by
  have hm := Sign.m_nonneg (Sign.interaction_symm β p) (Sign.interaction_nonneg hβ.le p)
    (fun _ => hh.le) x
  have hM := Sign.M_nonneg (Sign.interaction_symm β p) (Sign.interaction_nonneg hβ.le p)
    (fun _ => hh.le) x
  have h₁ : Real.exp (-s) ≤ m₀ (position H p M₀ i) :=
    (hb.rep_good hH).trans (Route.field_le hβ p hh
      (fun j => by rw [abs_of_nonneg (hx j)]; exact hx' j) _)
  have h₂ : position H p M₀ i ∈ (box (5*H)).image (fun u => i+p u) :=
    mem_image_of_mem _ (inside hH (rep_mem (x := values p M₀ i) hH))
  have h₃ := Route.mass_le hh hm hM w h₂
  rw [Real.exp_neg] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos (2*s)).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (show s ≤ 2*s by linarith)) (mul_nonneg (mul_nonneg hh.le (hm _)) (sq_nonneg _)))
  rw [← mul_assoc, mul_left_comm _ h,mul_comm (Real.exp s)]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hh.le
    ((inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mp h₁)) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry
end
