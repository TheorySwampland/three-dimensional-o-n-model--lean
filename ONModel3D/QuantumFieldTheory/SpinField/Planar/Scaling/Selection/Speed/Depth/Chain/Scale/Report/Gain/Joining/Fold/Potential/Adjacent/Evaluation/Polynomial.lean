module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Whole
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! A finite real polynomial records both the physical samples and the retained formal coefficients. -/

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

def Fits (k m : ℕ) (F : Direction) (f : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧
    (∀ i ≤ k, coeff i F = p.coeff i) ∧ ∀ t, p.eval t = f t

theorem Fits.congr (h : Fits k m F f) (hF : ∀ i ≤ k, coeff i F = coeff i G)
    (hf : ∀ t, f t = g t) : Fits k m G g := by
  obtain ⟨p,hp,hu,hv⟩ := h
  exact ⟨p,hp,fun i hi => (hF i hi).symm.trans (hu i hi),fun t => (hv t).trans (hf t)⟩

theorem Fits.mono (h : Fits k m F f) (hk : d ≤ k) (hm : m ≤ n) : Fits d n F f := by
  obtain ⟨p,hp,hu,hv⟩ := h
  exact ⟨p,hp.trans hm,fun i hi => hu i (hi.trans hk),hv⟩

theorem Fits.zero (k m : ℕ) : Fits k m 0 (fun _ => 0) :=
  ⟨0,by simp,by simp,by simp⟩

theorem Fits.constant (k m : ℕ) (c : ℝ) : Fits k m (C c) (fun _ => c) := by
  refine ⟨Polynomial.C c,by simp,fun i _ => ?_,by simp⟩
  simp only [coeff_C,Polynomial.coeff_C]

theorem Fits.power (k : ℕ) (hn : n ≤ m) : Fits k m (X^n) (fun t => t^n) := by
  refine ⟨Polynomial.X^n,by simpa using hn,fun i _ => ?_,by simp⟩
  simp only [coeff_X_pow,Polynomial.coeff_X_pow,eq_comm]

theorem Fits.add (h : Fits k m F f) (h' : Fits k m G g) :
    Fits k m (F+G) (fun t => f t+g t) := by
  obtain ⟨p,hp,hu,hv⟩ := h
  obtain ⟨q,hq,ha,hb⟩ := h'
  refine ⟨p+q,(Polynomial.natDegree_add_le ..).trans (max_le hp hq),fun i hi => ?_,
    fun t => by rw [Polynomial.eval_add,hv,hb]⟩
  rw [map_add,Polynomial.coeff_add,hu i hi,ha i hi]

theorem Fits.sub (h : Fits k m F f) (h' : Fits k m G g) :
    Fits k m (F-G) (fun t => f t-g t) := by
  obtain ⟨p,hp,hu,hv⟩ := h
  obtain ⟨q,hq,ha,hb⟩ := h'
  refine ⟨p-q,(Polynomial.natDegree_sub_le ..).trans (max_le hp hq),fun i hi => ?_,
    fun t => by rw [Polynomial.eval_sub,hv,hb]⟩
  rw [map_sub,Polynomial.coeff_sub,hu i hi,ha i hi]

theorem Fits.mul (h : Fits k m F f) (h' : Fits k n G g) :
    Fits k (m+n) (F*G) (fun t => f t*g t) := by
  obtain ⟨p,hp,hu,hv⟩ := h
  obtain ⟨q,hq,ha,hb⟩ := h'
  refine ⟨p*q,(Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add hp hq),fun i hi => ?_,
    fun t => by rw [Polynomial.eval_mul,hv,hb]⟩
  rw [coeff_mul,Polynomial.coeff_mul]
  refine sum_congr rfl fun a h => ?_
  have := mem_antidiagonal.mp h
  rw [hu a.1 (by omega),ha a.2 (by omega)]

theorem Fits.scale (h : Fits k m F f) (c : ℝ) : Fits k m (c • F) (fun t => c • f t) := by
  refine (((Fits.constant k 0 c).mul h).mono le_rfl (by omega : 0+m ≤ m)).congr ?_ (fun _ => rfl)
  intro i _
  rw [coeff_C_mul,map_smul,smul_eq_mul]

theorem Fits.sum {I : Type} {T : Finset I} {V : I → Direction} {u : I → ℝ → ℝ}
    (h : ∀ i ∈ T, Fits k m (V i) (u i)) :
    Fits k m (∑ i ∈ T, V i) (fun t => ∑ i ∈ T, u i t) := by
  induction T using Finset.induction_on with
  | empty => simpa only [sum_empty] using Fits.zero k m
  | @insert i T hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
