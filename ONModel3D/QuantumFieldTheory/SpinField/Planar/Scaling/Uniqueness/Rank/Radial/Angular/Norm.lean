module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Mirror.Definition
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Each weighted row budget controls the norm of a signed magnetic
word. The same insertion weight works after the two spheres are
exchanged, as both the edge and the charge comparison are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

variable {a : Sheet} {P : Slice s} {d : Fin P.n → ℝ} {b : Fin a.n → ℝ} {C : ℝ}

def rate (Δ C : ℝ) := 2 * (C + 24 * cost Δ) + 1

theorem rate_one (Δ : ℝ) (hC : 1 ≤ C) : 1 ≤ rate Δ C :=
  le_add_of_nonneg_left (mul_nonneg zero_le_two
    (add_nonneg (zero_le_one.trans hC) (mul_nonneg (by norm_num) (cost_pos _).le)))

theorem Ready.mirror (hr : Ready Δ C P d) : Ready Δ C P.mirror d := by
  refine ⟨hr.size,hr.pos,hr.le,?_⟩
  intro i
  change Fin P.n at i
  refine le_trans (le_of_eq ?_) (hr.row i)
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if (!(P.q i)) = (!(P.q j)) then 0 else
    d i*d j*edge Δ (s • inversion (P.z i)) (s • inversion (P.z j))) = slot Δ P.q P.z d i j
  rw [edge_scale Δ P.pos,edge_inv Δ (P.good.2.1 i) (P.good.2.1 j)]
  simp only [slot]
  cases P.q i <;> cases P.q j <;> simp

theorem Slice.inside (P : Slice s) (a : Sheet) (i : Fin (P.push a).n) :
    radius ((P.push a).z i) ≤ 1/2 := by
  change Fin (P.n + a.n) at i
  change radius (Fin.append P.z (s • a.z) i) ≤ _
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact P.upper _
  | right i =>
    rw [Fin.append_right,Pi.smul_apply,radius_smul P.pos.le]
    exact (mul_le_of_le_one_right P.pos.le (a.good.2.2 i).le).trans
      (P.small.trans (by norm_num))

theorem Budget.norm (h : Budget Δ C a b) (hd : 1/2 < Δ) (hC : 1 ≤ C)
    (g : Geometry K Δ) (he : Estimate K Δ) (hs : ∀ i, radius (a.z i) ≤ 1/2) :
    (∏ i, b i) * ‖signed K Δ a‖ ≤ rate Δ C ^ a.n := by
  have hi : Function.Injective (positions a) :=
    (a.word (fun _ => 0)).joint_distinct (a.word (fun _ => 0))
  have hp (i) : 0 ≤ reflected b i := by
    rw [reflected]
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact (h.pos j).le
    | right j => rw [Fin.append_right]; exact (h.pos j).le
  have hD : 0 ≤ C + 24 * cost Δ :=
    add_nonneg (zero_le_one.trans hC) (mul_nonneg (by norm_num) (cost_pos _).le)
  have hh := he hi hp hD (h.doubled hd hs)
  have hw : (∏ i, reflected b i) = (∏ i, b i)^2 := by
    simp only [reflected,Fin.prod_univ_add,Fin.append_left,Fin.append_right,sq]
  rw [hw,pow_add] at hh
  apply le_of_sq_le_sq _ (pow_nonneg (zero_le_one.trans (rate_one Δ hC)) _)
  rw [mul_pow,← real_inner_self_eq_norm_sq,signed_gram g,sq (rate Δ C ^ a.n)]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
