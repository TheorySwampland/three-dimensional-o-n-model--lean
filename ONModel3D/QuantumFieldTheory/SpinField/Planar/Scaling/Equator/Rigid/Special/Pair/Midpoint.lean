module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A single interior mirror gives the uniform price for replacing
microscopic differences by physical secants. It does not move with
the length of the secant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian Filter MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete.Common (TensorWindow)
open Peak.Wall (initial terminal)
open Shell (mirror mirror_bound_of_twist)

variable {ν : Mesh.Grid.Law} {k : ℕ} {α κ A ξ : ℝ}

private theorem inside {t : ℝ} (h : 2 ≤ initial (1/64) t) :
    8 * initial (1/64) t < terminal t / 2 := by
  have hl : (initial (1/64) t:ℝ) ≤ 1/64 * terminal t := Nat.floor_le (by positivity)
  have hh : (2:ℝ) ≤ initial (1/64) t := by exact_mod_cast h
  have hs : 16*initial (1/64) t + 2 ≤ terminal t := by
    exact_mod_cast (show 16*(initial (1/64) t:ℝ) + 2 ≤ terminal t by linarith)
  omega

theorem midpoint (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hp : Mesh.Parameters α κ) (hA : 0 ≤ A)
    (ht : TensorWindow (trajectory ν k hk D α κ A) ξ) (hξ : 0 < ξ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop,
      let U := trajectory ν k hk D α κ A t
      ∀ i j, mirror ν (fun σ => U σ i j) (terminal t / 2) ≤ B / Real.exp t ^ 3 := by
  obtain ⟨E,hE,he⟩ := Hole.tensor_fraction hν hk D hp hA ht hξ
  obtain ⟨C,hC,hb⟩ := mirror_bound_of_twist hν Current.bounded_twist
  have hρ : (0:ℝ) < 1/64 := by norm_num
  refine ⟨C * E * 256^3,by positivity,?_⟩
  filter_upwards [he _ hρ,Hole.fraction_bounds hρ] with t hh hl
  intro U i j
  let r := initial (1/64) t
  obtain ⟨h₁,h₂,_,h₃⟩ := hh
  have hr : 0 < r := (by decide : 0 < 2).trans_le hl.1
  have hx := Displacement.inBox_bounded ν (h₁ i j).1 (h₂ i j)
  refine (hb r hr _ hx.measurable hx.memLp hx.dependsOn _ (inside hl.1)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h₃ i j) hC.le).trans ?_
  have hd := hl.2.1
  simp only [Selection.Speed.spacing,Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _)] at hd
  have ha : Real.exp t ≤ 256 * (r:ℝ) := by unfold r; linarith only [hd]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ha 3)
    (by positivity : 0 ≤ C * E)).trans_eq ?_
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
