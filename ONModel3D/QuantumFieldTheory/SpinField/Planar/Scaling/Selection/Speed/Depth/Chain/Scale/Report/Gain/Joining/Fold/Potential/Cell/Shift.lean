module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Extract

/-! Shift the order of a fixed test before interpolation. Its contribution at positive degree has at least one insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open scoped Classical

variable {n i j : ℕ} {x y : Pair}

set_option maxHeartbeats 700000


open Update.Power (extract weight_power)

def shifted (n r : ℕ) (x : Pair) :=
  ∑ i ∈ range n, extract ((n+1)^2) n (fun t => t^r * coeff (i+1) (x.2 t))

theorem shifted_basis {r : ℕ} (hr : r < n) (hl : i ≤ j) (hh : j ≤ n*i) :
    coeff (n-r) (basis j i).1 = shifted n r (basis j i) := by
  change coeff (n-r) ((X : Direction)^j) =
    ∑ k ∈ range n, extract ((n+1)^2) n (fun t => t^r * coeff (k+1) (mono (t^j) i))
  rw [coeff_X_pow]
  by_cases hi : 0 < i ∧ i ≤ n
  · rw [sum_eq_single_of_mem (i-1) (mem_range.mpr (by omega))]
    · have h0 := Nat.mul_le_mul_left n hi.2
      have hb : r+j ≤ (n+1)^2 := by rw [sq,Nat.add_mul,Nat.mul_add,one_mul,mul_one]; omega
      simp only [extract,mono,coeff_C_mul_X_pow,Nat.sub_add_cancel hi.1,ite_true,smul_eq_mul,
        ← pow_add]
      rw [weight_power hb]
      exact if_congr (by omega) rfl rfl
    intro k _ hk
    simp only [extract,mono,coeff_C_mul_X_pow,ite_eq_right (show k+1 ≠ i by omega),
      mul_zero,smul_zero,sum_const_zero]
  have hx : n-r ≠ j := by
    by_cases hi' : i = 0
    · rw [hi',mul_zero] at hh
      omega
    omega
  rw [ite_eq_right hx,eq_comm]
  refine sum_eq_zero fun k hk => ?_
  have := mem_range.mp hk
  simp only [extract,mono,coeff_C_mul_X_pow,ite_eq_right (show k+1 ≠ i by omega),mul_zero,
    smul_zero,sum_const_zero]

theorem shifted_span {r : ℕ} (hr : r < n) (h : x ∈ span n) :
    coeff (n-r) x.1 = shifted n r x := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,i,hl,hh,rfl⟩ := hx
    exact shifted_basis hr hl hh
  | zero => simp [shifted,extract]
  | add a b _ _ ha hb =>
    rw [Prod.fst_add,map_add,ha,hb]
    simp only [shifted,Prod.snd_add,Pi.add_apply,map_add,mul_add,extract,smul_add,Finset.sum_add_distrib]
  | smul c a _ ha =>
    rw [Prod.smul_fst,map_smul,ha]
    simp only [shifted,Prod.smul_snd,Pi.smul_apply,map_smul,extract,Finset.mul_sum,smul_eq_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem linked.shift (h : linked n x) {r : ℕ} (hr : r < n) :
    coeff (n-r) x.1 = ∑ i ∈ range n,
      extract ((n+1)^2) n (fun t => t^r * coeff (i+1) (x.2 t)) := by
  obtain ⟨z,hz,he⟩ := h
  rw [(he (n-r) (Nat.sub_le ..)).1,shifted_span hr hz,shifted]
  exact sum_congr rfl fun i hi => congrArg (extract _ _) (funext fun t =>
    congrArg (t^r * ·) ((he (i+1) (mem_range.mp hi)).2 t).symm)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
