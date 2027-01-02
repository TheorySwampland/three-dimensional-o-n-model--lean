module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Packing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! One lower bound per occupied name, integrated over a single interval of positive radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical

variable {I : Type} {z : I → Point 2} {R : I → ℝ}
    {T : Finset (ℕ × Site)} {j : ℕ} {a c u D : ℝ}

def credit (c : ℝ) : ℝ := unitVolume / (4*c)^3 * Real.log 2

theorem credit_pos (hc : 0 < c) : 0 < credit c :=
  mul_pos (div_pos unitVolume_pos (by positivity)) (Real.log_pos one_lt_two)

variable [Fintype I]

theorem compare (ha : 0 < a) (hc : 0 < c) (hu : u ∈ Ioc (c*a) (2*(c*a)))
    (hT : ∀ w ∈ T, w.1 = j) (hn : ∀ w ∈ T, Close z R c a w.2) :
    T.card * (unitVolume / (4*c)^3) * u⁻¹ ≤ density z R u := by
  have hp : 0 < u := (mul_pos hc ha).trans hu.1
  have hd : u / (4*c) ≤ a/2 := (div_le_iff₀ (by positivity : 0 < 4*c)).mpr
    (by linarith only [hu.2])
  unfold density
  rw [le_div_iff₀ (by positivity : 0 < u^4)]
  calc
    _ = T.card * ((u / (4*c))^3 * unitVolume) := by field_simp
    _ ≤ T.card * ((a/2)^3 * unitVolume) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hd _) unitVolume_pos.le) (Nat.cast_nonneg _)
    _ ≤ _ := packing ha hu.1.le hT hn

theorem layer (ha : 0 < a) (hc : 0 < c) (hR : ∀ i, 0 < R i)
    (hT : ∀ w ∈ T, w.1 = j) (hn : ∀ w ∈ T, Close z R c a w.2) :
    omega z R (c*a) + T.card * credit c ≤ omega z R (2*(c*a)) := by
  have h := mul_pos hc ha
  have h' : c*a ≤ 2*(c*a) := by linarith only [h]
  have hi := Network.Volume.integrable z R (2*(c*a)) hR
  have h₂ := hi.mono_set (Set.Ioc_subset_Ioc_left h.le)
  unfold omega
  rw [← Set.Ioc_union_Ioc_eq_Ioc h.le h',
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi.mono_set (Set.Ioc_subset_Ioc_right h')) h₂]
  refine add_le_add le_rfl ?_
  have hh : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc (c*a) (2*(c*a))) :=
    continuousOn_id.inv₀ fun _ hr => (h.trans_le hr.1).ne'
  have hi' := (hh.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
  calc
    _ = ∫ u in Ioc (c*a) (2*(c*a)), T.card * (unitVolume / (4*c)^3) * u⁻¹ := by
      rw [integral_const_mul,← intervalIntegral.integral_of_le h',integral_inv_of_pos h
        (h.trans_le h'),mul_div_cancel_right₀ _ h.ne',credit,mul_assoc]
    _ ≤ _ := setIntegral_mono_on (hi'.const_mul _) h₂ measurableSet_Ioc
      fun _ hu => compare ha hc hu hT hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end
