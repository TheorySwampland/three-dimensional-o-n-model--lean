module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Topology.Order.IntermediateValue

/-! The product-one locus of the radii is invariant under inversion.
It meets every translation orbit of separated configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction
open QFTInfra.Foundation (Point Config)
open UniqueCFT.Kelvin (positions radius_inv)
open FirstZero.Ball (Away)

variable {n : ℕ} {x : Config 2 n}

def size (x : Config 2 n) := ∏ i, radius (x i)

def Surface (x : Config 2 n) : Prop := Function.Injective x ∧ size x = 1

theorem Surface.away (h : Surface x) : Away x := by
  intro i hi
  have hz : size x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, radius])
  exact one_ne_zero (h.2.symm.trans hz)

theorem Surface.inverse (h : Surface x) : Surface (positions x) := by
  refine ⟨Reflect.injective h.1, ?_⟩
  have hr (i) : radius (positions x i) = (radius (x i))⁻¹ := radius_inv (h.away i)
  simp only [size, hr, Finset.prod_inv_distrib]
  exact (congrArg (·⁻¹) h.2).trans inv_one

theorem translate (hx : Function.Injective x) :
    ∃ b : Point 2, Surface (fun i => x i + b) := by
  cases n with
  | zero => exact ⟨0, Function.injective_of_subsingleton _, by simp [size]⟩
  | succ n =>
    let f := fun b : Point 2 => size (fun i => x i + b)
    have hc : Continuous f := by unfold f size radius; fun_prop
    have hz : f (-x 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [radius])
    obtain ⟨C, hC⟩ := (Set.finite_range (fun i => -(x i 0))).bddAbove
    let b : Point 2 := Pi.single 0 (C + 1)
    have hb : 1 ≤ f b := by
      apply Finset.one_le_prod₀
      intro i _
      have hi : 1 ≤ (x i + b) 0 := by
        have hu : -(x i 0) ≤ C := hC (Set.mem_range_self i)
        rw [Pi.add_apply, show b 0 = C+1 by simp [b]]
        linarith only [hu]
      refine (hi.trans (le_abs_self _)).trans ?_
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (x i + b) 0).trans (Collision.norm_le_radius _)
    obtain ⟨a, ha⟩ := intermediate_value_univ (-x 0) b hc
      (show (1:ℝ) ∈ Set.Icc _ _ from ⟨hz.le.trans zero_le_one, hb⟩)
    exact ⟨a, fun _ _ h => hx (add_right_cancel h), ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
end
