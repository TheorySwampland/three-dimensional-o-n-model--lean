module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Decay.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Model

import Mathlib.Tactic.Ring

/-! A lower energy rescales each block step by a scalar of size
at most one relative to the degree-three reverse step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference Critical MeasureTheory Meet.Reading Meet.Reading.Orbit
open Letter.Packet.Field (Model)
open Letter.Packet (Absolute Extends)
open Orbit.Moment (size size_nonneg price)
open LocalTest (regular reverse)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}

def atEnergy (d : ℝ) (v : Model Q Δ m A) : Module.End ℝ (regular v.fixed) :=
  (width m:ℝ)^d • reverse v.estimates

variable (v : Model Q Δ m A)

theorem atEnergy_extends (d : ℝ) : Extends (atEnergy d v) :=
  ⟨(width m:ℝ)^d • Orbit.step v.fixed,fun _ => rfl⟩

private theorem size_smul (k p : ℕ) (x : Hilbert v.q) (c : ℝ) (hc : 0 ≤ c) :
    size v.fixed k p (c • x) = c * size v.fixed k p x := by
  have hNorm (y : Hilbert v.q) : lpNorm (⇑(c • y)) p v.q.toMeasure =
      c * lpNorm (⇑y) p v.q.toMeasure := by
    rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul ..),toReal_eLpNorm,lpNorm_const_smul,
      coe_nnNorm,Real.norm_of_nonneg hc]
  unfold size price
  simp_rw [map_smul,hNorm,mul_left_comm (Orbit.weight _ _) c]
  rw [tsum_mul_left]

theorem atEnergy_absolute {d : ℝ} (hd : d ≤ 3) (x : regular v.fixed)
    (h : Absolute (fun t : ℕ => ((scaledReverse v.estimates)^t) x)) :
    Absolute (fun t : ℕ => ((atEnergy d v)^t) x) := by
  let c := (width m:ℝ)^(d-3)
  have hw : 1 < (width m:ℝ) := (by norm_num : (1:ℝ) < 2).trans v.wide
  have hw' : (0:ℝ) < width m := zero_lt_one.trans hw
  have hc : 0 ≤ c := Real.rpow_nonneg hw'.le _
  have hc' : c ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hw.le (sub_nonpos.mpr hd)).trans_eq (Real.rpow_zero _)
  have he : atEnergy d v = c • scaledReverse v.estimates := by
    unfold atEnergy scaledReverse c
    rw [smul_smul,← Real.rpow_ofNat (width m:ℝ) 3,← Real.rpow_add hw']
    rw [show d-3+(3:ℝ)=d by ring]
  intro k p hp
  refine Summable.of_nonneg_of_le (fun _ => size_nonneg ..) (fun t => ?_) (h k p hp)
  change size v.fixed k p (((atEnergy d v)^t) x).val ≤
    size v.fixed k p (((scaledReverse v.estimates)^t) x).val
  rw [he,smul_pow,LinearMap.smul_apply,Submodule.coe_smul_of_tower,size_smul v k p _ _ (pow_nonneg hc _)]
  exact mul_le_of_le_one_left (size_nonneg ..) (pow_le_one₀ hc hc')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
