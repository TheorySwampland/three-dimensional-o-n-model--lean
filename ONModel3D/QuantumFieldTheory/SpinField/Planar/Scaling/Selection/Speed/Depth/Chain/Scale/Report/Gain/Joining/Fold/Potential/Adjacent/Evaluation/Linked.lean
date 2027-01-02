module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Polynomial

/-! Truncate each physical factor at its own outer order while retaining the same linked detector curve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Ancestor.Marginal.Grade (linked agrees basis mono span)
open Actual.Overlap.Interpolation (whole)
open Actual.Update.Power (extract weight_power)
open scoped Classical

variable {N m n d k h : ℕ} {F G : Direction} {f g : ℝ → ℝ}

open Actual.Ancestor.Marginal.Grade (Pair)
variable {x : Pair} {i j : ℕ}

theorem generator (hk : k ≤ m) (hm : m ≤ n) (hl : i ≤ j) (hu : j ≤ n*i) :
    Fits k (n^2) (basis j i).1 (fun t => whole m ((basis j i).2 t)) := by
  by_cases hi : i ≤ m
  · have hj : j ≤ n^2 := hu.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (hi.trans hm))
    refine (Fits.power k hj).congr (fun _ _ => rfl) fun t => ?_
    change t^j = whole m (mono (t^j) i)
    rw [whole,sum_eq_single_of_mem i (mem_range_succ_iff.mpr hi)]
    · rw [mono,coeff_C_mul_X_pow,ite_eq_left rfl]
    intro a _ ha
    rw [mono,coeff_C_mul_X_pow,ite_eq_right ha]
  refine (Fits.zero k _).congr ?_ ?_
  · intro a ha
    rw [basis,coeff_X_pow,ite_eq_right (show a ≠ j by omega),map_zero]
  intro t
  refine (sum_eq_zero fun a ha => ?_).symm
  have h₀ := mem_range_succ_iff.mp ha
  change coeff a (mono (t^j) i) = 0
  rw [mono,coeff_C_mul_X_pow,ite_eq_right (show a ≠ i by omega)]

theorem linear (hk : k ≤ m) (hm : m ≤ n) (hx : x ∈ span n) :
    Fits k (n^2) x.1 (fun t => whole m (x.2 t)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,i,hl,hu,rfl⟩ := hx
    exact generator hk hm hl hu
  | zero => simpa [whole] using Fits.zero k (n^2)
  | add x y _ _ h g =>
    simpa only [whole,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,sum_add_distrib] using h.add g
  | smul c x _ h =>
    simpa only [whole,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,smul_sum] using h.scale c

theorem of_linked (hk : k ≤ m) (hm : m ≤ n) (h : linked n x) :
    Fits k (n^2) x.1 (fun t => whole m (x.2 t)) := by
  obtain ⟨z,hz,he⟩ := h
  refine (linear hk hm hz).congr (fun i hi => (he i ((hi.trans hk).trans hm)).1.symm) ?_
  exact fun t => sum_congr rfl fun i hi => ((he i ((mem_range_succ_iff.mp hi).trans hm)).2 t).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
