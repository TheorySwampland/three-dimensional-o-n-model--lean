module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross.Data
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample.Put
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
import Mathlib.Tactic

/-! Exterior flips act only on the component signs in the axial part
of the crossing energy. The initial sign of a component can be absorbed
into the averaging variable. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross

open FixedCenter.Large.Sign (flip unit flip_hidden unit_mul unit_one unit_sq)
open Resample (put put_in put_out sum_cube)
open Cut (cube emb)

variable {N : ℕ+} {Λ : Finset Site} {z : Site} {r : ℕ}

theorem cube_eq (β : ℝ) (a : Fin N) (hi : cube z r ⊆ Λ) (υ : Pattern N Λ) :
    crossing β a (cube z r) υ =
      ∑ x : ↥(box r), (β * ∑ y ∈ neighbors Λ z r x.val, Flag.axis a υ y) * (υ (emb hi x)).val a := by
  rw [crossing, sum_cube, ← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : z + x.val ∈ Λ := hi (Finset.mem_image_of_mem _ x.property)
  rw [Flag.axis_of_mem a υ hx, ← mul_assoc, mul_right_comm]
  rfl

private theorem coefficient (β : ℝ) (a : Fin N) (hi : cube z r ⊆ Λ) (rep : ↥Λ → ↥Λ)
    (σ : Pattern N Λ) (τ : Pattern N (box r)) (ε δ : ↥Λ → ℤˣ) {s : ↥Λ → ℤˣ}
    (hout : ∀ x : ↥Λ, x.val ∉ cube z r → s x = ε (rep x))
    (hδ : ∀ x : ↥Λ, unit (δ (rep x)) * (σ x).val a = |(σ x).val a|) (x : ↥(box r)) :
    (β * ∑ y ∈ neighbors Λ z r x.val, Flag.axis a (flip a s (put hi σ τ)) y) =
      ∑ k, unit (ε k * δ k) * coupling β a z r rep σ k x := by
  simp only [coupling, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy₁,hy₂⟩ := outside hy
  let v : ↥Λ := ⟨y,hy₁⟩
  simp only [part, dite_eq_left hy₁, Flag.axis_of_mem _ _ hy₁, flip_hidden,
    mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change β * (unit (s v) * (put hi σ τ v).val a) =
    unit (ε (rep v) * δ (rep v)) * (β * |(σ v).val a|)
  rw [hout v hy₂, put_out hi σ τ v hy₂, unit_mul, ← hδ v, mul_left_comm _ β, mul_assoc, ← mul_assoc (unit (δ (rep v))),
    ← sq, unit_sq, one_mul]

theorem cross_eq (β : ℝ) (a : Fin N) (hi : cube z r ⊆ Λ) (rep : ↥Λ → ↥Λ)
    (σ : Pattern N Λ) (τ : Pattern N (box r)) (ε δ : ↥Λ → ℤˣ) {s : ↥Λ → ℤˣ}
    (hin : ∀ x : ↥Λ, x.val ∈ cube z r → s x = 1)
    (hout : ∀ x : ↥Λ, x.val ∉ cube z r → s x = ε (rep x))
    (hδ : ∀ x : ↥Λ, unit (δ (rep x)) * (σ x).val a = |(σ x).val a|) :
    crossing β a (cube z r) (flip a s (put hi σ τ)) =
      ∑ k, unit (ε k * δ k) * LeeYang.projection (coupling β a z r rep σ k) a τ := by
  rw [cube_eq β a hi]
  conv_rhs =>
    simp only [LeeYang.projection, Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (emb hi x).val ∈ cube z r := Finset.mem_image_of_mem _ x.property
  rw [flip_hidden, hin _ hx, unit_one, one_mul, put_in, coefficient β a hi rep σ τ ε δ hout hδ,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross
