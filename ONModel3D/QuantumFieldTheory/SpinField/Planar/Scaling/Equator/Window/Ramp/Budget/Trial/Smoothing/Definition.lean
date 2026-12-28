module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.Positivity

/-! A signed lattice kernel of arbitrary order. Each nonzero
dilation is injective, so averaging a high difference over a whole
cube gives a bound per site without a loss at the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card box_mem_iff)

def axis (i : Fin 3) : Site := Pi.single i 1

def mixed (L : List (Fin 3)) (f : Site → ℝ) :=
  L.foldr (fun i g => fwdDiff (axis i) g) f

def coefficient (b k : ℕ) : ℝ :=
  -((-1:ℝ)^b) * ((-1)^(b-(k+1)) * (b.choose (k+1):ℝ))

def mass (b : ℕ) : ℝ :=
  3^b + ∑ k ∈ range b, |coefficient b k|

def copies (s k : ℕ) := (box (s-1)).image fun u => (k+1) • u

def w (b s : ℕ) (x : Site) : ℝ :=
  ((box (s-1)).card:ℝ)⁻¹ * ∑ k ∈ range b,
    if x ∈ copies s k then coefficient b k else 0

def K (b s : ℕ) (f : Site → ℝ) : ℝ :=
  ∑ x ∈ box (b*s), w b s x * f x

theorem mass_pos (b : ℕ) : 0 < mass b := by
  unfold mass
  positivity

theorem scale_bound (b : ℕ) : (3:ℝ)^b ≤ mass b :=
  le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))

theorem mass_bound (b : ℕ) : (∑ k ∈ range b, |coefficient b k|) ≤ mass b :=
  le_add_of_nonneg_left (by positivity)

variable {b s k : ℕ}

theorem copies_injective (k : ℕ) :
    Function.Injective fun u : Site => (k+1) • u := by
  intro x y h
  funext i
  have he := congrFun h i
  simp only [Pi.smul_apply,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (by positivity : ((k+1:ℕ):ℤ) ≠ 0) he

theorem copies_card (s k : ℕ) : (copies s k).card = (box (s-1)).card :=
  card_image_of_injective _ (copies_injective k)

theorem copies_subset (s : ℕ) (hk : k < b) : copies s k ⊆ box (b*s) := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  refine (box_mem_iff ..).mpr fun i => ?_
  have h₁ := (box_mem_iff ..).mp hu i
  rw [Pi.smul_apply,nsmul_eq_mul]
  have h₂ : |u i| ≤ ((s-1:ℕ):ℤ) := abs_le.mpr h₁
  rw [← abs_le,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg _)).trans
    (by exact_mod_cast (Nat.mul_le_mul hk (Nat.sub_le s 1)))

theorem size (hs : 1 ≤ s) : (s:ℝ)^3 ≤ (box (s-1)).card := by
  rw [box_card]
  exact_mod_cast Nat.pow_le_pow_left (by omega : s ≤ 2*(s-1)+1) 3

theorem card_pos (hs : 1 ≤ s) : 0 < ((box (s-1)).card:ℝ) :=
  (show (0:ℝ) < (s:ℝ)^3 by positivity).trans_le (size hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
