module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Spatial.Definition
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-! # Spatial column weights and finite torus averages -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open StatisticalMechanics
open Cylinder.High (Torus)
open NonGaussian (betaChi)

private theorem prod_rotate {T B D : Type*} [Fintype T] [Fintype B] [Fintype D]
    (f : T → B → D → ℝ) :
    (∏ i, ∏ j, ∏ t, f t i j) = ∏ t, ∏ i, ∏ j, f t i j := by
  calc
    _ = ∏ i, ∏ t, ∏ j, f t i j := Finset.prod_congr rfl fun _ _ => Finset.prod_comm
    _ = _ := Finset.prod_comm

variable (n : ℕ) (L b d : ℕ+)

/-- The column path weight is the torus weight times the uniform mass of one configuration. -/
theorem path_repack (u : Torus L b d → Angular.Bits n) :
    (spatial n L).path (repack n L b d u) =
      (Fintype.card (Torus L b d → Angular.Bits n) : ℝ)⁻¹ *
        Slab.Torus.weightWith Angular.canonical betaChi (Cylinder.High.box L b d) n u := by
  let C : ℝ := (Fintype.card (Angular.Bits n) : ℝ)⁻¹
  let s (t : ZMod L.val) (i : ZMod b.val) (j : ZMod d.val) := Angular.canonical n (u (t,i,j))
  let B (t : ZMod L.val) (i : ZMod b.val) (j : ZMod d.val) :=
    Kernel.bond betaChi (s t i j) (s t (i+1) j)
  let D (t : ZMod L.val) (i : ZMod b.val) (j : ZMod d.val) :=
    Kernel.bond betaChi (s t i j) (s t i (j+1))
  let T (t : ZMod L.val) (i : ZMod b.val) (j : ZMod d.val) :=
    Kernel.bond betaChi (s t i j) (s (t+1) i j)
  have hweight : Slab.Torus.weightWith Angular.canonical betaChi (Cylinder.High.box L b d) n u =
      ∏ t, ∏ i, ∏ j, B t i j * D t i j * T t i j := by
    rw [Slab.Torus.weightWith, Flat.bonds betaChi L b d]
    simp only [Fintype.prod_prod_type, Prod.mk_add_mk, add_zero, Function.comp_apply, B, D, T, s]
  have hcard : (∏ _ : ZMod L.val, ∏ _ : ZMod b.val, ∏ _ : ZMod d.val, C) =
      (Fintype.card (Torus L b d → Angular.Bits n) : ℝ)⁻¹ := by
    calc
      _ = ∏ _ : Torus L b d, C := by simp only [Fintype.prod_prod_type]
      _ = _ := by simp only [C, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]
  calc
    _ = ∏ i, ∏ j, ∏ t, C * (B t i j * D t i j * T t i j) := by
      rw [Model.path]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      change (∏ t, C * T t i j) * (∏ t, D t i j) * (∏ t, B t i j) = _
      simp only [Finset.prod_mul_distrib]
      ac_rfl
    _ = ∏ t, ∏ i, ∏ j, C * (B t i j * D t i j * T t i j) := prod_rotate _
    _ = (∏ _ : ZMod L.val, ∏ _ : ZMod b.val, ∏ _ : ZMod d.val, C) *
        (∏ t, ∏ i, ∏ j, B t i j * D t i j * T t i j) := by simp only [Finset.prod_mul_distrib]
    _ = _ := by rw [hcard, hweight]

/-- Summing the spatial path weights recovers the ordinary finite-angle partition. -/
theorem sum_path :
    (∑ x : Field (SpinRow n L) b.val d.val, (spatial n L).path x) = Flat.Z n L b d := by
  rw [← (repack n L b d).sum_comp (fun x => (spatial n L).path x),
    Flat.Z, Slab.Torus.partitionWith, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => path_repack n L b d u

theorem sum_path_one :
    (∑ x : Field (SpinRow n L) b.val d.val, ((spatial n L).path x : ℂ)) = (Flat.Z n L b d : ℂ) := by
  rw [← Complex.ofReal_sum, sum_path]

/-- A spatial observable summed against path weights equals the flat partition
times its normalized torus average. -/
theorem sum_path_weighted (F : Field (SpinRow n L) b.val d.val → ℂ) :
    (∑ x, ((spatial n L).path x : ℂ) * F x) =
      (Flat.Z n L b d : ℂ) * Slab.Torus.averageWith Angular.canonical betaChi
        (Cylinder.High.box L b d) n (F ∘ repack n L b d) := by
  let Z := Flat.Z n L b d
  let C : ℝ := (Fintype.card (Torus L b d → Angular.Bits n) : ℝ)⁻¹
  let weight := Slab.Torus.weightWith Angular.canonical betaChi (Cylinder.High.box L b d) n
  let e := repack n L b d
  have hZ : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Flat.Z_pos n L b d).ne'
  calc
    _ = ∑ u, ((spatial n L).path (e u) : ℂ) * F (e u) :=
      (e.sum_comp (fun x => ((spatial n L).path x : ℂ) * F x)).symm
    _ = (C : ℂ) * ∑ u, (weight u : ℂ) * F (e u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show (spatial n L).path (e u) = C * weight u from path_repack n L b d u,
        Complex.ofReal_mul, mul_assoc]
    _ = _ := by
      simp only [Slab.Torus.averageWith, Complex.real_smul, Function.comp_apply]
      change _ = (Z : ℂ) * (((Z⁻¹ : ℝ) : ℂ) * _)
      rw [Complex.ofReal_inv Z, ← mul_assoc, mul_inv_cancel₀ hZ, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
