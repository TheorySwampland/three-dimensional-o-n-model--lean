module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Product

/-! Independent common shifts on the two arrays of bands.
Each panel reads only its own half of the shifted coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open Letter.Window (Near)
open scoped ENNReal

open Mesh.Height.Minimum (cube mem_cube measurable_cube volume_cube)
open Block.Band (main mid unit start stop margin)
open Block (center width)
open Classical

variable {I : Type} [Fintype I]
    {n L : ℕ} {c v : Site} {C : Near × I → Finset Site} {tag : Near × I → Bool}
    {m δ : ℝ}

def half (b : Bool) (q : Fin (n+n) → ℝ) (k : Fin n) :=
  if b then q (Fin.natAdd n k) else q (Fin.castAdd n k)

theorem half_mem (b : Bool) {q : Fin (n+n) → ℝ} (hq : q ∈ cube _) :
    half b q ∈ cube (Fin n) := by
  apply mem_cube.mpr
  intro k
  unfold half
  split <;> exact mem_cube.mp hq _

@[simp] theorem half_left (u t : Fin n → ℝ) : half false (Fin.append u t) = u := by
  funext i
  simp [half]

@[simp] theorem half_right (u t : Fin n → ℝ) : half true (Fin.append u t) = t := by
  funext i
  rw [half,ite_eq_left rfl, Fin.append_right]

def shift (c : Site) (L : ℕ) (v : Site) (C : Near × I → Finset Site)
    (tag : Near × I → Bool) (δ : ℝ) (q : Fin (n+n) → ℝ) (i : Near × I) : ℝ :=
  δ * amount c L v C tag i (half (tag i) q)

omit [Fintype I] in
theorem measurable_shift (c : Site) (L : ℕ) (v : Site) (C : Near × I → Finset Site)
    (tag : Near × I → Bool) (δ : ℝ) : Measurable (shift (n := n) c L v C tag δ) := by
  unfold shift amount
  refine Measurable.of_eval fun i => measurable_const.mul ?_
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  split_ifs with hk
  · unfold half
    split_ifs <;> exact measurable_pi_apply _
  · exact measurable_const

theorem Test.shift_mem (h : Test n c L v C tag) (hd : 0 ≤ δ)
    {q : Fin (n+n) → ℝ} (hq : q ∈ cube _) (i : Near × I) :
    shift c L v C tag δ q i ∈ Set.Icc (0:ℝ) δ := by
  have hh := h.amount_mem i (half_mem (tag i) hq)
  exact ⟨mul_nonneg hd hh.1,mul_le_of_le_one_right hd hh.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
