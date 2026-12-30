module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Layer
import Mathlib.Tactic.Ring

/-! Coupling the thermal port labels gives the Gram matrix of the assembled section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open _root_.Matrix
open scoped Classical Kronecker

variable (β : Length.Band)

open Finset
open Planar.Recovery.Plane.Pressure.Thermal.Joint (ports mix)

variable {X Y : Type} {d : Double X} {e : Double Y}

private theorem legs_relabel {I J : Type} [Fintype I] [Fintype J]
    (n : ℕ) (γ : I ≃ J) (x : J → Angular.Bits n) (z : I → Angular.Bits n) :
    Strip.Board.Layer.legs β n x (z ∘ γ.symm) = Strip.Board.Layer.legs β n (x ∘ γ) z := by
  calc
    _ = ∏ i, Strip.Board.Layer.gram β n (x (γ i)) (z (γ.symm (γ i))) :=
      (γ.prod_comp (fun j => Strip.Board.Layer.gram β n (x j) (z (γ.symm j)))).symm
    _ = _ := by simp [Strip.Board.Layer.legs]

theorem openLegs_ports [Fintype X] [Fintype Y] (n : ℕ)
    (γ : ∀ j, d.Cut j ≃ e.Cut j) (u : d.SpinTable n) (v : e.SpinTable n) :
    (∑ y, Strip.Board.Layer.openLegs β n (d.bind 1) (d.bind 0) u y *
      Strip.Board.Layer.openLegs β n (e.bind 1) (e.bind 0) v (ports n γ y)) =
      Kernel.vertical (β : ℝ) (Angular.canonical n) (u ∘ d.bind 1) (v ∘ e.bind 1 ∘ γ 1) *
        Kernel.vertical (β : ℝ) (Angular.canonical n) (u ∘ d.bind 0) (v ∘ e.bind 0 ∘ γ 0) := by
  rw [← Strip.Board.Layer.legs_eq, ← Strip.Board.Layer.legs_eq, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr (by ext; simp) fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun j _ => ?_
  change Strip.Board.Layer.legs β n (u ∘ d.bind 1) i * Strip.Board.Layer.legs β n (u ∘ d.bind 0) j *
      (Strip.Board.Layer.legs β n (v ∘ e.bind 1) (i ∘ (γ 1).symm) *
        Strip.Board.Layer.legs β n (v ∘ e.bind 0) (j ∘ (γ 0).symm)) = _
  rw [legs_relabel, legs_relabel]
  simp only [Function.comp_assoc]
  ring

private def link [Fintype X] [Fintype Y] (n : ℕ)
    (w : d.SpinTable n × e.SpinTable n → ℝ) :
    Matrix (d.SpinTable n × e.SpinTable n) (d.SpinTable n × e.SpinTable n) ℝ :=
  Matrix.of fun u v => w u * Strip.Board.Layer.legs β n u.1 v.1 * Strip.Board.Layer.legs β n u.2 v.2

private theorem mix_eq_gram [Fintype X] [Fintype Y] (n : ℕ)
    (d : Double X) (e : Double Y) (γ : ∀ j, d.Cut j ≃ e.Cut j)
    (w : d.SpinTable n × e.SpinTable n → ℝ)
    (hw : ∀ u v, Strip.Board.Double.weight β d n u * Strip.Board.Double.weight β e n v *
      (∑ y, Strip.Board.Layer.openLegs β n (d.bind 1) (d.bind 0) u y *
        Strip.Board.Layer.openLegs β n (e.bind 1) (e.bind 0) v (ports n γ y)) = w (u,v)^2) :
    mix (Strip.Board.Double.layer β d n) (Strip.Board.Double.layer β e n ∘ ports n γ) = (link β n w)ᵀ * link β n w := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [mix, Matrix.sum_apply, kronecker_apply, Strip.Board.Double.layer, Layer.layer, Matrix.of_apply,
    Function.comp_apply, Matrix.mul_apply, Matrix.transpose_apply, link]
  rw [Fintype.sum_prod_type (f := fun x : d.SpinTable n × e.SpinTable n =>
    w x * Strip.Board.Layer.legs β n x.1 i * Strip.Board.Layer.legs β n x.2 j *
      (w x * Strip.Board.Layer.legs β n x.1 k * Strip.Board.Layer.legs β n x.2 l))]
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) fun v _ => ?_
  calc
    _ = Strip.Board.Double.weight β d n u * Strip.Board.Double.weight β e n v *
        (∑ y, Strip.Board.Layer.openLegs β n (d.bind 1) (d.bind 0) u y *
          Strip.Board.Layer.openLegs β n (e.bind 1) (e.bind 0) v (ports n γ y)) *
        (Strip.Board.Layer.legs β n u i * Strip.Board.Layer.legs β n v j * Strip.Board.Layer.legs β n u k * Strip.Board.Layer.legs β n v l) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) fun y _ => by ring
    _ = _ := by rw [hw]; ring

private theorem close_link [Fintype X] [Fintype Y] (n : ℕ)
    (w : d.SpinTable n × e.SpinTable n → ℝ) (u v : d.SpinTable n × e.SpinTable n) :
    (link β n w * (link β n w)ᵀ) u v = w u * w v *
      (Kernel.vertical (β : ℝ) (Angular.canonical n) u.1 v.1 *
        Kernel.vertical (β : ℝ) (Angular.canonical n) u.2 v.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, ← Strip.Board.Layer.legs_eq, ← Strip.Board.Layer.legs_eq,
    Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun j _ => ?_
  simp only [link, Matrix.of_apply, Matrix.transpose_apply]
  ring

variable [Fintype X] [Fintype Y] {Z : Type} [Fintype Z] [DecidableEq Z]

theorem layer_trace (n : ℕ) (L : ℕ+) (d : Double X) (e : Double Y)
    (γ : ∀ j, d.Cut j ≃ e.Cut j)
    (E : (d.SpinTable n × e.SpinTable n) ≃ (Z → Angular.Bits n)) (f g : Z → Z)
    (hvertical : ∀ u v,
      Kernel.vertical (β : ℝ) (Angular.canonical n) u.1 v.1 *
        Kernel.vertical (β : ℝ) (Angular.canonical n) u.2 v.2 =
        Kernel.vertical (β : ℝ) (Angular.canonical n) (E u) (E v))
    (hhorizontal : ∀ u v, Strip.Board.Double.weight β d n u * Strip.Board.Double.weight β e n v *
      (∑ y, Strip.Board.Layer.openLegs β n (d.bind 1) (d.bind 0) u y *
        Strip.Board.Layer.openLegs β n (e.bind 1) (e.bind 0) v (ports n γ y)) =
        (Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
          (Kernel.half (β : ℝ) (Angular.canonical n) f g (E (u,v)))^2) :
    ((mix (Strip.Board.Double.layer β d n) (Strip.Board.Double.layer β e n ∘ ports n γ))^L.val).trace =
      Periodic.Z β n L f g := by
  let c : ℝ := (Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg _)
  let w (u : d.SpinTable n × e.SpinTable n) : ℝ :=
    Real.sqrt c * Kernel.half (β : ℝ) (Angular.canonical n) f g (E u)
  have hw : ∀ u v, Strip.Board.Double.weight β d n u * Strip.Board.Double.weight β e n v *
      (∑ y, Strip.Board.Layer.openLegs β n (d.bind 1) (d.bind 0) u y *
        Strip.Board.Layer.openLegs β n (e.bind 1) (e.bind 0) v (ports n γ y)) = w (u,v)^2 := by
    intro u v
    dsimp only [w]
    rw [hhorizontal, mul_pow, Real.sq_sqrt hc]
  have he : Matrix.reindex E E (link β n w * (link β n w)ᵀ) = Strip.Board.transfer β n f g := by
    ext x y
    change (link β n w * (link β n w)ᵀ) (E.symm x) (E.symm y) = Strip.Board.transfer β n f g x y
    rw [close_link, hvertical]
    simp only [w, Equiv.apply_symm_apply]
    calc
      _ = (Real.sqrt c * Real.sqrt c) *
          (Kernel.half (β : ℝ) (Angular.canonical n) f g x *
            Kernel.vertical (β : ℝ) (Angular.canonical n) x y *
            Kernel.half (β : ℝ) (Angular.canonical n) f g y) := by ring
      _ = c * (Kernel.half (β : ℝ) (Angular.canonical n) f g x *
          Kernel.vertical (β : ℝ) (Angular.canonical n) x y *
          Kernel.half (β : ℝ) (Angular.canonical n) f g y) := by rw [Real.mul_self_sqrt hc]
      _ = _ := by
        unfold Strip.Board.transfer Kernel.transfer c
        let F : Fintype (Z → Angular.Bits n) := inferInstance
        let F' := @Pi.instFintype Z (fun _ => Angular.Bits n)
          (fun a b => Classical.propDecidable (a = b)) ‹Fintype Z› (fun _ => inferInstance)
        exact congrArg (fun m : ℕ => (m : ℝ)⁻¹ *
          (Kernel.half (β : ℝ) (Angular.canonical n) f g x *
            Kernel.vertical (β : ℝ) (Angular.canonical n) x y *
            Kernel.half (β : ℝ) (Angular.canonical n) f g y))
          (@Fintype.card_congr _ _ F F' (Equiv.refl _))
  rw [← Strip.Board.transfer_trace, mix_eq_gram β n d e γ w hw, ← he, Layer.trace_reindex]
  exact Matrix.trace_mul_pow_comm_of_ne_zero _ _ L.ne_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint
end
