module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Cut

/-! Extract from the sum of all outer orders in a single sample. A slot of
order up to n can carry physical degree as large as n squared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation

open Finset PowerSeries WordJet
open Ancestor.Marginal.Grade
open Update.Power (extract weight weight_power)
open scoped Classical

variable {n d i j : ℕ} {x : Pair}

def whole (n : ℕ) (g : Direction) : ℝ := ∑ i ∈ range (n+1), coeff i g

theorem basis_whole (hd : d ≤ n) (hl : i ≤ j) (hh : j ≤ n*i) :
    coeff d (basis j i).1 = extract (n^2) d (fun t => whole n ((basis j i).2 t)) := by
  rw [basis,coeff_X_pow]
  by_cases hi : i ≤ n
  · have hj : j ≤ n^2 := hh.trans (by rw [sq]; exact Nat.mul_le_mul_left _ hi)
    have he (t : ℝ) : whole n (mono (t^j) i) = t^j := by
      rw [whole,sum_eq_single_of_mem i (mem_range_succ_iff.mpr hi)]
      · rw [mono,coeff_C_mul_X_pow,ite_eq_left rfl]
      intro k _ hk
      rw [mono,coeff_C_mul_X_pow,ite_eq_right hk]
    simp only [he,extract,smul_eq_mul]
    rw [weight_power hj]
    exact if_congr eq_comm rfl rfl
  have he (t : ℝ) : whole n (mono (t^j) i) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hki : k ≠ i := (mem_range_succ_iff.mp hk).trans_lt (not_le.mp hi) |>.ne
    rw [mono,coeff_C_mul_X_pow,ite_eq_right hki]
  simp only [he,extract,smul_zero,sum_const_zero,ite_eq_right (show d ≠ j by omega)]

theorem span_whole (hd : d ≤ n) (h : x ∈ span n) :
    coeff d x.1 = extract (n^2) d (fun t => whole n (x.2 t)) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,i,hl,hh,rfl⟩ := hx
    exact basis_whole hd hl hh
  | zero => simp [whole,extract]
  | add a b _ _ ha hb =>
    rw [Prod.fst_add,map_add,ha,hb]
    simp only [whole,Prod.snd_add,Pi.add_apply,map_add,extract,smul_add,Finset.sum_add_distrib]
  | smul c a _ ha =>
    rw [Prod.smul_fst,map_smul,ha]
    simp only [whole,Prod.smul_snd,Pi.smul_apply,map_smul,extract,Finset.smul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem coefficient (hd : d ≤ n) (h : linked n x) :
    coeff d x.1 = extract (n^2) d (fun t => whole n (x.2 t)) := by
  obtain ⟨z,hz,he⟩ := h
  rw [(he d hd).1,span_whole hd hz]
  exact congrArg (extract _ _) (funext fun t =>
    sum_congr rfl fun i hi => ((he i (mem_range_succ_iff.mp hi)).2 t).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation
end
