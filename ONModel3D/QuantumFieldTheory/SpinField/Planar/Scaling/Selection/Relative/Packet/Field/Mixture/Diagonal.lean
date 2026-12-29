module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mixture.Definition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The cell volume costs at most two powers of the square root of the
volume. The influence hypothesis therefore absorbs the diagonal part
at every integer order starting with two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Mixture

open Reference Stress QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A : Type} [Fintype A] {m p r : ℕ}
    {κ : ℝ} {K : Channel (width m) A}

theorem volume (hc : Meet.Mixing.Interior K) : (Fintype.card ↥K.cell:ℝ) ≤ (width m:ℝ)^3 := by
  have h : K.cell ⊆ box m := by
    intro i hi
    rw [box_mem_iff]
    intro k
    have hd := hc _ hi k
    unfold width at hd
    push_cast at hd
    constructor <;> linarith only [hd,le_abs_self (i k),neg_le_abs (i k)]
  rw [Fintype.card_coe,← Nat.cast_pow,Nat.cast_le]
  simpa only [box_card,width] using Finset.card_le_card h

theorem saving (hp : 2 ≤ p) (hκ : 0 ≤ κ)
    (hs : (16*(r:ℝ)^3)*κ*(width m:ℝ)^(3/2:ℝ) ≤ 1) :
    κ^p * ((r^3:ℕ):ℝ)^p * (2:ℝ)^p * (width m:ℝ)^3 ≤ (1/8:ℝ)^p := by
  have hw : (1:ℝ) ≤ width m := by exact_mod_cast width_pos m
  have hd : 1 ≤ (width m:ℝ)^(3/2:ℝ) := Real.one_le_rpow hw (by norm_num)
  have he : (width m:ℝ)^3 ≤ ((width m:ℝ)^(3/2:ℝ))^p := by
    refine le_trans ?_ (pow_le_pow_right₀ hd hp)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ κ^p * ((r^3:ℕ):ℝ)^p * (2:ℝ)^p)).trans ?_
  rw [← mul_pow,← mul_pow,← mul_pow,Nat.cast_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  linarith only [hs]

theorem absorb {D : ℝ} (hD : 0 ≤ D) (hp : 0 < p) :
    ∃ ε > (0:ℝ), (1/8:ℝ)^p + D * ε ≤ (1/2:ℝ)^p := by
  have he : 0 < (1/2:ℝ)^p - (1/8:ℝ)^p :=
    sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) hp.ne')
  refine ⟨((1/2:ℝ)^p - (1/8:ℝ)^p)/(D+1),by positivity,?_⟩
  rw [← le_sub_iff_add_le',← mul_div_assoc,div_le_iff₀ (by positivity : 0 < D+1)]
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Mixture
end
