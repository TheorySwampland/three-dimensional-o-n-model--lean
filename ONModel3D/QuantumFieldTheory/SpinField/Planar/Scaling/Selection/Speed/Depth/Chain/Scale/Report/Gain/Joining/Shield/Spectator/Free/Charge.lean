module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same forest partition with two different mark prices. The incoming edge factor occurs exactly once per branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

open Mobius.Table (unit)
open Diagram.Forest (subtree children roots length)
open Mobius.Table (kids_eq kids_inside kids_apart extent_pos extent_le)
variable {C L : ℝ} {b : ℕ} {j : Branch s}

def charge (A B C L q : ℝ) (x : Data s) (i : Branch s) : ℝ :=
  C⁻¹ * ∏ j ∈ subtree A B x univ i, ((C*L) * q^length j)

theorem charge_positive (hC : 1 ≤ C) (hL : 1 ≤ L) (hq : 0 ≤ q) (i : Branch s) :
    0 ≤ charge A B C L q x i := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  exact mul_nonneg (inv_nonneg.mpr hc) (prod_nonneg fun _ _ => by positivity)

theorem charge_mono (hC : 1 ≤ C) (hL : 1 ≤ L) (hq : 0 ≤ q) (hq' : q ≤ H) (i : Branch s) :
    charge A B C L q x i ≤ charge A B C L H x i := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity)
    fun j _ => ?_) (inv_nonneg.mpr hc)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' _) (mul_nonneg hc hl)

theorem collect (hC : 1 ≤ C) (J : Finset (Branch s)) :
    C^J.card * (∏ i ∈ J, charge A B C L q x i) =
      ∏ i ∈ J, ∏ j ∈ subtree A B x univ i, ((C*L) * q^length j) := by
  have hp := zero_lt_one.trans_le hC
  unfold charge
  rw [prod_mul_distrib,prod_const,← mul_assoc,← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_mul]

theorem charge_eq (hA : 1 < A) (hB : A^2 < B) (hC : 1 ≤ C) (hx : Valid A B x)
    (i : Branch s) :
    let J := kids B x (some i)
    charge A B C L q x i = L*q^length i * (C^J.card * ∏ j ∈ J, charge A B C L q x j) := by
  dsimp only
  rw [kids_eq hA hB hx,collect hC]
  let w := fun j : Branch s => (C*L) * q^length j
  have he : ∏ j ∈ subtree A B x univ i, w j =
      w i * ∏ j ∈ children A B x univ (some i), ∏ t ∈ subtree A B x univ j, w t := by
    apply Additive.ofMul.injective
    simpa only [ofMul_mul,ofMul_prod] using
      (Diagram.Forest.sum_subtree hx hA hB (D := univ) (mem_univ i)
        (fun j => Additive.ofMul (w j))).symm
  change C⁻¹ * (∏ j ∈ subtree A B x univ i, w j) = _
  rw [he]
  have hp := zero_lt_one.trans_le hC
  simp only [w,mul_assoc,inv_mul_cancel_left₀ hp.ne']

theorem charge_total (hA : 1 < A) (hB : A^2 < B) (hC : 1 ≤ C) (hx : Valid A B x) :
    C^(kids B x none).card * (∏ i ∈ kids B x none, charge A B C L q x i) =
      (C*L)^endpoints s * q^marks s := by
  rw [kids_eq hA hB hx,collect hC]
  let w := fun j : Branch s => (C*L) * q^length j
  have he : ∏ i ∈ roots A B x univ, ∏ j ∈ subtree A B x univ i, w j = ∏ j, w j := by
    apply Additive.ofMul.injective
    simpa only [ofMul_prod] using
      Diagram.Forest.sum_roots_subtree hx hA hB univ (fun j => Additive.ofMul (w j))
  change (∏ i ∈ roots A B x univ, ∏ j ∈ subtree A B x univ i, w j) = _
  rw [he]
  simp only [w,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,card_univ,
    Diagram.Forest.card_branch,Diagram.Forest.sum_length,mul_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
