module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Angular

/-! Factoring out the leading energy gives a positive contraction.
Its powers converge strongly to the selected direction. No
compactness or uniform spectral gap is needed here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Neutral.Angular (step step_limit)
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t : ℝ}
    {v x : Space G Δ}

private theorem split_norm (hv : ⟪v,v⟫_ℝ = 1) (x : Space G Δ) :
    ‖x - ⟪x,v⟫_ℝ • v‖^2 = ‖x‖^2 - ⟪x,v⟫_ℝ^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,← real_inner_self_eq_norm_sq v,hv]
  ring

theorem step_unit (k : ℕ) : UnitRadius (step k) :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩

theorem step_succ (k : ℕ) : step (k+1) = step 1 * step k := by
  simp only [step,Nat.cast_add,Nat.cast_one,← Real.exp_add]
  congr 1
  ring

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (he : Eigen G Δ p v) (hp : 0 ≤ p) (hv : ⟪v,v⟫_ℝ = 1)
include hc hb he hp

include hv in
theorem contract (ht : UnitRadius t) (hx : x ∈ sector p v) :
    ‖normalized G Δ p t x‖ ≤ ‖x‖ := by
  have hh : x - ⟪x,v⟫_ℝ • v ∈ (Band G Δ p)ᗮ := hx
  have hl := Threshold.scale_le (p := p) hc hb hp ht hh
  rw [sub_self,Real.rpow_zero,one_mul] at hl
  change ‖normalized G Δ p t (x - ⟪x,v⟫_ℝ • v)‖ ≤ _ at hl
  have hs := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [← residual hc hb he ht,split_norm hv,split_norm hv,coordinate hc hb he ht] at hs
  exact le_of_sq_le_sq (by linarith only [hs]) (norm_nonneg _)

theorem limit (hx : x ∈ sector p v) :
    Tendsto (fun t => normalized G Δ p t x) (𝓝[>] 0) (𝓝 (⟪x,v⟫_ℝ • v)) := by
  have hh : x - ⟪x,v⟫_ℝ • v ∈ (Band G Δ p)ᗮ := hx
  have ht := (Threshold.vanish hc hb hp hh).add_const (⟪x,v⟫_ℝ • v)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [Layer.eventually_unit] with t ht
  change normalized G Δ p t (x - ⟪x,v⟫_ℝ • v) + _ = _
  rw [← residual hc hb he ht,coordinate hc hb he ht,sub_add_cancel]

omit hp in
def heat : sector p v →L[ℝ] sector p v :=
  (normalized G Δ p (step 1)).restrict fun _ hx => invariant hc hb he (step_unit _) hx

omit hp in
theorem iterate (k : ℕ) (x : sector p v) :
    ((heat hc hb he ^ k) x).val = normalized G Δ p (step k) x.val := by
  induction k with
  | zero =>
    rw [pow_zero,show step 0 = 1 by simp [step],normalized,smul_apply,
      flow_one hc hb,Real.one_rpow,inv_one,one_smul]
    rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change normalized G Δ p (step 1) ((heat hc hb he ^ k) x).val = _
    rw [ih,norm_mul hc hb (step_unit _) (step_unit _),← step_succ k]

theorem fixed {x : sector p v} (hx : heat hc hb he x = x) :
    x.val = ⟪x.val,v⟫_ℝ • v := by
  have hk (k : ℕ) : (heat hc hb he ^ k) x = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,ih,hx]
  refine tendsto_nhds_unique (tendsto_const_nhds (x := x.val))
    (((limit hc hb he hp x.property).comp step_limit).congr fun k => ?_)
  rw [Function.comp_apply,← iterate hc hb he k x,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
