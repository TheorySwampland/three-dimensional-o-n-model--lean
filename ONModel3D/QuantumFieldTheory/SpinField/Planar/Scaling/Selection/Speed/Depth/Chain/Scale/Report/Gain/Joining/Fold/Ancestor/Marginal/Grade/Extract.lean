module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Cut


/-! Extraction at physical order n. Only insertion counts 0 through n occur, so the n squared interpolation used in the update is exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open scoped Classical

variable {n i j : ℕ} {x y : Pair}

open Update.Power (extract weight weight_power)

def read (n : ℕ) (x : Pair) :=
  ∑ i ∈ range (n+1), extract (n^2) n (fun t => coeff i (x.2 t))

theorem read_basis (hl : i ≤ j) (hh : j ≤ n*i) :
    coeff n (basis j i).1 = read n (basis j i) := by
  change coeff n ((X : Direction) ^ j) =
    ∑ k ∈ range (n+1), extract (n^2) n (fun t => coeff k (mono (t^j) i))
  rw [coeff_X_pow]
  by_cases hi : i ≤ n
  · rw [sum_eq_single_of_mem i (mem_range_succ_iff.mpr hi)]
    · have hj : j ≤ n^2 := hh.trans (by rw [sq];exact Nat.mul_le_mul_left _ hi)
      simp only [extract,mono,coeff_C_mul_X_pow,ite_true,smul_eq_mul]
      rw [weight_power hj]
      exact if_congr eq_comm rfl rfl
    intro k _ hk
    simp only [extract,mono,coeff_C_mul_X_pow,ite_eq_right hk,smul_zero,sum_const_zero]
  rw [ite_eq_right (show n ≠ j by omega),eq_comm]
  exact Finset.sum_eq_zero fun k hk => by
    have hki : k ≠ i := (mem_range_succ_iff.mp hk).trans_lt (not_le.mp hi) |>.ne
    simp only [extract,mono,coeff_C_mul_X_pow,ite_eq_right hki,smul_zero,sum_const_zero]

theorem read_span (h : x ∈ span n) : coeff n x.1 = read n x := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,i,hl,hh,rfl⟩ := hx
    exact read_basis hl hh
  | zero => simp [read,extract]
  | add a b _ _ ha hb =>
    rw [Prod.fst_add,map_add,ha,hb]
    simp only [read,Prod.snd_add,Pi.add_apply,map_add,extract,smul_add,Finset.sum_add_distrib]
  | smul c a _ ha =>
    rw [Prod.smul_fst,map_smul,ha]
    simp only [read,Prod.smul_snd,Pi.smul_apply,map_smul,extract,Finset.smul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm _ _ _

theorem linked.coefficient (h : linked n x) :
    coeff n x.1 = ∑ i ∈ range (n+1), extract (n^2) n (fun t => coeff i (x.2 t)) := by
  obtain ⟨z,hz,he⟩ := h
  rw [(he n le_rfl).1,read_span hz,read]
  exact sum_congr rfl fun i hi =>
    congrArg (extract _ _) (funext (he i (mem_range_succ_iff.mp hi)).2).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
