module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Contraction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge.Basic
import Mathlib.Tactic.Abel

/-! Charge cancellation and labelled exchange at any positive temperature
in the free phase. All exchanges use the state of the given row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open NonGaussian.Bridge.Arm
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Collision (State siteMoment siteMoment_re finite_siteMoment)
open Collision.Removal (mark mark_erase)

variable {ν : State}

theorem siteMoment_real (hν : Return.Active ν) (p n : List Site) :
    siteMoment ν p n = ((siteMoment ν p n).re : ℂ) := by
  obtain ⟨β, hb, rfl⟩ := hν
  obtain ⟨Λ, q, _, hm⟩ := finite_siteMoment p n
  rw [hm]
  exact Complex.ext rfl (XY.free_moment_real hb.1.le q)

theorem siteMoment_nonneg (hν : Return.Active ν) (p n : List Site) :
    0 ≤ (siteMoment ν p n).re := by
  rw [siteMoment_re]
  exact hν.corr_nonneg _

theorem siteMoment_singleton (hν : Return.Active ν) (a b : Site) :
    siteMoment ν [a] [b] = (twoPoint ν (a - b) : ℂ) := by
  rw [siteMoment_real hν, siteMoment_re, labels_cons, labels_cons, labels_nil,
    mul_one, mul_one]
  exact congrArg Complex.ofReal (hν.corr_dipole a b)

/-- Remove the first positive leg and any single negative leg. Repeated
sites are counted once for each occurrence on the right. -/
theorem siteMoment_remove (hν : Return.Active ν) (a : Site) (p n : List Site) :
    (siteMoment ν (a :: p) n).re ≤
      (n.map fun b => twoPoint ν (a - b) * (siteMoment ν p (n.erase b)).re).sum := by
  have h := hν.corr_leg (labels (a :: p) / labels n) 1 a p n (div_one _)
  rw [Dipole.corr_one, mul_one] at h
  rw [siteMoment_re]
  refine h.trans_eq (legSum_congr fun b hb => ?_)
  have he : labels n = XY.evaluation b * labels (n.erase b) :=
    (List.prod_map_erase XY.evaluation hb).symm
  have hr : labels (a :: p) / labels n * XY.evaluation b / XY.evaluation a =
      labels p / labels (n.erase b) := by
    rw [labels_cons, he]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  rw [hr, one_mul, hν.corr_dipole, siteMoment_re, mul_comm]
  rfl

private theorem excess_zero (hν : Return.Active ν) (p n : List Site)
    (h : n.length < p.length) : siteMoment ν p n = 0 := by
  induction p generalizing n with
  | nil => simp at h
  | cons a p ih =>
    have he : (n.map fun b => twoPoint ν (a - b) * (siteMoment ν p (n.erase b)).re).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hn : 0 < n.length := List.length_pos_of_mem hb
      have hlt : (n.erase b).length < p.length := by
        rw [List.length_erase_of_mem hb]
        rw [List.length_cons] at h
        omega
      rw [ih _ hlt, Complex.zero_re, mul_zero]
    have hz := le_antisymm ((siteMoment_remove hν a p n).trans_eq he)
      (siteMoment_nonneg hν (a :: p) n)
    rw [siteMoment_real hν, hz, Complex.ofReal_zero]

theorem siteMoment_unbalanced (hν : Return.Active ν) {p n : List Site}
    (hne : p.length ≠ n.length) : siteMoment ν p n = 0 := by
  rcases hne.lt_or_gt with h | h
  · rw [siteMoment_real hν, siteMoment_re, ← readCharge_inv, inv_div, ← siteMoment_re, ← siteMoment_real hν, excess_zero hν _ _ h]
  · exact excess_zero hν p n h


/-- Compare the isolated edge a,b with the complete charge word.
Its partners from the other positive labels are the only error. -/
theorem site_reverse (hν : Return.Active ν) (a b : Site) (p n : List Site) :
    (siteMoment ν [a] [b]).re * (siteMoment ν p n).re ≤
      (siteMoment ν (a::p) (b::n)).re +
        mark (fun t m => (siteMoment ν [t] [b]).re * (siteMoment ν (a::m) n).re) p := by
  have h := hν.corr_leg (evaluation a / evaluation b) (labels p / labels n) a n (b :: p) (by
    rw [labels_cons]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel)
  have he : evaluation a / evaluation b * evaluation b / evaluation a = 1 := by
    rw [div_mul_cancel,div_self']
  have hx : labels p / labels n * evaluation a / evaluation b = labels (a::p) / labels (b::n) := by
    rw [labels_cons,labels_cons]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [siteMoment_re,siteMoment_re,siteMoment_re,labels_cons,labels_cons,labels_nil,mul_one,mul_one]
  rw [legSum_cons,he,hx,Dipole.corr_one,one_mul] at h
  refine h.trans_eq (congrArg (_ + ·) ?_)
  rw [mark_erase]
  · apply legSum_congr
    intro t ht
    have hp : labels p = evaluation t * labels (p.erase t) :=
      (List.prod_map_erase evaluation ht).symm
    have h₁ : evaluation a / evaluation b * evaluation t / evaluation a = evaluation t / evaluation b := by
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel
    have h₂ : labels p / labels n * evaluation a / evaluation t =
        labels (a::p.erase t) / labels n := by
      rw [hp,labels_cons]
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel
    rw [h₁,h₂,siteMoment_re,siteMoment_re,labels_cons t,labels_cons b,labels_nil,mul_one,mul_one]
    rfl
  · intro t m k hmk
    have hmk' : labels m = labels k := (hmk.map evaluation).prod_eq
    rw [siteMoment_re ν (a::m),siteMoment_re ν (a::k),labels_cons,labels_cons,hmk']


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
