module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Rows.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At a fixed physical enlargement, the annular diameter eventually
lies below the susceptibility cutoff. Apply the finite history estimate
and normalize the row before taking the next spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White

open Critical NonGaussian MeasureTheory Filter
open Collision (State)
open Length.Return (Active)
open Stress.Fixed.Construction.Displacement.Report.White (unit floor_geometry)

open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.White
  (Index band signal amplitude translated_square)
open Block (row)

variable {ν : State} {r : ℕ}
open QFTInfra.Foundation
open Planar.Recovery.Block.Compression (radius radius_pos radius_grows)

theorem normalize (hν : Active ν) (hr : 0 < r)
    (T D : ℝ) :
    (amplitude ν T r ^ 2 / 2)^2 * (D * unit ν (2*(3*r))) =
      T^4 / 864 * D / (r:ℝ)^3 := by
  have hx := (show ∀ t, 0 < boxSum ν t from Critical.susceptibility_pos hν.regular.nonneg) (2*(3*r))
  rw [Stress.Fixed.Construction.Displacement.Report.White.amplitude,div_pow,div_pow,Real.sq_sqrt hx.le]
  unfold unit
  push_cast
  field_simp
  ring


variable {a : ℕ → Spacing} {rows : ℕ → State} {η L : ℝ}

private theorem diameter (ha : Vanishing a) (K : ℕ) :
    ∀ᶠ i : ℕ in atTop, ((2*(3*radius K (a i)):ℕ):ℝ) ≤ 48*K*(a i).val⁻¹ := by
  filter_upwards [ha.eventually_lt_const one_pos] with i hi
  have hp := (a i).property
  have hx : 1 ≤ (a i).val⁻¹ := (one_le_inv₀ hp).mpr hi.le
  have hy := (Nat.ceil_lt_add_one (inv_nonneg.mpr hp.le)).le
  rw [Planar.Recovery.Block.Compression.radius,Planar.Recovery.Block.Compression.width,
    Recovery.Layer.radius]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg K),
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg K)]

theorem rows_of_regular (hν : ∀ i, Active (rows i)) (ha : Vanishing a) (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ A > (0:ℝ), ∀ᶠ i in atTop, ∀ r : ℕ, (r:ℝ) ≤ A*(a i).val⁻¹ →
      Charge.Regular (boxSum (rows i)) (3/2+η) L r) : Compression.Rows rows a := by
  intro K hK T hT
  obtain ⟨D,hD,h⟩ := bubble_le hη hL
  let C := T^4 / 864
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C*D,by positivity,fun d hd => ?_⟩
  obtain ⟨n,hn,hn'⟩ := difference_small hη hL (show 0 < d/C by positivity)
  refine ⟨n,hn,?_⟩
  have ht := (radius_grows hK).comp (Ratio.tendsto_atBot_of_vanishing ha)
  filter_upwards [ht.eventually hn',diameter ha K,hg (48*K) (by positivity)] with i hi hw hg'
  simp only [Function.comp_apply] at hi
  let r := radius K (a i)
  have hr' := radius_pos hK (a i)
  have hist (t : ℕ) (ht : t ≤ 2*(3*r)) := hg' t ((Nat.cast_le.mpr ht).trans hw)
  have hr := hi (hν i) hist
  constructor
  · intro j
    have hx (z : Site) (hz : z ∈ band r) : z-j.1.val ∈ box (2*(3*r)) :=
      sub_mem_double_box (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp j.1.property).1
    have hb := (translated_square (rows i) hx).trans (h (hν i) _ (by omega) (hist _ le_rfl))
    rw [row_square (hν i)]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (normalize (hν i) hr' T D)
  · intro j k hjk hdiff
    have hb := hr _ j.1.property _ k.1.property hdiff
    rw [row_gap (hν i) j k hjk]
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
    rw [normalize (hν i) hr' T (d/C)]
    exact congrArg (· / (r:ℝ)^3) (mul_div_cancel₀ d hC.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White
end
