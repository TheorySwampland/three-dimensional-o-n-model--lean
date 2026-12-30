module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Spatial.Definition
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-! Spatial column weights and finite-volume averages throughout the temperature interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Chess

open StatisticalMechanics
open Cylinder.High (Torus)
open Equator.Loop.Time.Light
open Slab.Chess (Model SpinRow repack)
open Slab.Chess renaming Field → ChessField
open scoped ComplexOrder

variable (β : Length.Band)

def spatial (n : ℕ) (L : ℕ+) : Model (SpinRow n L) where
  atom x := ∏ t, (Fintype.card (Slab.Angular.Bits n) : ℝ)⁻¹ *
    Slab.Kernel.bond (β : ℝ) (Slab.Angular.canonical n (x t)) (Slab.Angular.canonical n (x (t+1)))
  bond := Slab.Kernel.vertical (B := ZMod L.val) (β : ℝ) (Slab.Angular.canonical n)
  atom_nonneg _ := Finset.prod_nonneg fun _ _ =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Real.exp_pos _).le
  bond_nonneg _ _ := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  gram := Slab.Kernel.vertical_posSemidef (Length.in_band β.property).1.le (Slab.Angular.canonical n)

private theorem prod_rotate {T B D : Type*} [Fintype T] [Fintype B] [Fintype D]
    (f : T → B → D → ℝ) :
    (∏ i, ∏ j, ∏ t, f t i j) = ∏ t, ∏ i, ∏ j, f t i j := by
  calc
    _ = ∏ i, ∏ t, ∏ j, f t i j := Finset.prod_congr rfl fun _ _ => Finset.prod_comm
    _ = _ := Finset.prod_comm

variable (n : ℕ) (L b d : ℕ+)

/-- The column path weight is the torus weight times the uniform mass of one configuration. -/
theorem path_repack (u : Torus L b d → Slab.Angular.Bits n) :
    (spatial β n L).path (repack n L b d u) =
      (Fintype.card (Torus L b d → Slab.Angular.Bits n) : ℝ)⁻¹ *
        Slab.Torus.weightWith Slab.Angular.canonical (β : ℝ) (Cylinder.High.box L b d) n u := by
  let C : ℝ := (Fintype.card (Slab.Angular.Bits n) : ℝ)⁻¹
  let s (t : ZMod L.val) (i : ZMod b.val) (j : ZMod d.val) := Slab.Angular.canonical n (u (t,i,j))
  let B (t : ZMod L.val) (i : ZMod b.val) (j : ZMod d.val) :=
    Slab.Kernel.bond (β : ℝ) (s t i j) (s t (i+1) j)
  let D (t : ZMod L.val) (i : ZMod b.val) (j : ZMod d.val) :=
    Slab.Kernel.bond (β : ℝ) (s t i j) (s t i (j+1))
  let T (t : ZMod L.val) (i : ZMod b.val) (j : ZMod d.val) :=
    Slab.Kernel.bond (β : ℝ) (s t i j) (s (t+1) i j)
  have hweight : Slab.Torus.weightWith Slab.Angular.canonical (β : ℝ) (Cylinder.High.box L b d) n u =
      ∏ t, ∏ i, ∏ j, B t i j * D t i j * T t i j := by
    rw [Slab.Torus.weightWith, Slab.Flat.bonds (β : ℝ) L b d]
    simp only [Fintype.prod_prod_type, Prod.mk_add_mk, add_zero, Function.comp_apply, B, D, T, s]
  have hcard : (∏ _ : ZMod L.val, ∏ _ : ZMod b.val, ∏ _ : ZMod d.val, C) =
      (Fintype.card (Torus L b d → Slab.Angular.Bits n) : ℝ)⁻¹ := by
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
    (∑ x : ChessField (SpinRow n L) b.val d.val, (spatial β n L).path x) = Strip.Flat.Z β n L b d := by
  rw [← (repack n L b d).sum_comp (fun x => (spatial β n L).path x),
    Strip.Flat.Z, Slab.Torus.partitionWith, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => path_repack β n L b d u

theorem sum_path_one :
    (∑ x : ChessField (SpinRow n L) b.val d.val, ((spatial β n L).path x : ℂ)) = (Strip.Flat.Z β n L b d : ℂ) := by
  rw [← Complex.ofReal_sum, sum_path]

/-- A spatial observable summed against path weights equals the flat partition
times its normalized torus average. -/
theorem sum_path_weighted (F : ChessField (SpinRow n L) b.val d.val → ℂ) :
    (∑ x, ((spatial β n L).path x : ℂ) * F x) =
      (Strip.Flat.Z β n L b d : ℂ) * Slab.Torus.averageWith Slab.Angular.canonical (β : ℝ)
        (Cylinder.High.box L b d) n (F ∘ repack n L b d) := by
  let Z := Strip.Flat.Z β n L b d
  let C : ℝ := (Fintype.card (Torus L b d → Slab.Angular.Bits n) : ℝ)⁻¹
  let weight := Slab.Torus.weightWith Slab.Angular.canonical (β : ℝ) (Cylinder.High.box L b d) n
  let e := repack n L b d
  have hZ : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Strip.Flat.Z_pos β n L b d).ne'
  calc
    _ = ∑ u, ((spatial β n L).path (e u) : ℂ) * F (e u) :=
      (e.sum_comp (fun x => ((spatial β n L).path x : ℂ) * F x)).symm
    _ = (C : ℂ) * ∑ u, (weight u : ℂ) * F (e u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show (spatial β n L).path (e u) = C * weight u from path_repack β n L b d u,
        Complex.ofReal_mul, mul_assoc]
    _ = _ := by
      simp only [Slab.Torus.averageWith, Complex.real_smul, Function.comp_apply]
      change _ = (Z : ℂ) * (((Z⁻¹ : ℝ) : ℂ) * _)
      rw [Complex.ofReal_inv Z, ← mul_assoc, mul_inv_cancel₀ hZ, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Chess
end
