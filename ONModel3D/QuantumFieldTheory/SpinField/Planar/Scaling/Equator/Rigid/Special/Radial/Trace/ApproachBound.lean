module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Limit
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic.Positivity

/-! Leave a fixed heat factor in the second slot. For each input the
boundary limit is uniform in translation. Uniform boundedness then gives
an operator estimate independent of the vanishing diagonal heat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}
    (g : Germ R p κ) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v))
    (hc : Clock (time R) p)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    {z v : H} {d : ℝ}

def preheated (z : H) (k : κ) (d e : ℝ) : H →L[ℝ] ((ℝ × ℂ) →ᵇ ℂ) :=
  (IsBoundedLinearMap.toContinuousLinearMap _
    ((bilinear hR (g.op k e e)).isBoundedLinearMap_right z)).comp ((p d).restrictScalars ℝ)

theorem preheated_apply (z : H) (k : κ) (d e : ℝ) (x : H) :
    preheated g hR z k d e x = row g hR z (p d x) k e := rfl

include hT hc hsym

theorem row_bounded (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R)) (k : κ) :
    ∃ C : ℝ, ∀ e ∈ Ioc (0:ℝ) 1, ‖row g hR z v k e‖ ≤ C := by
  obtain ⟨f,hf,_⟩ := limit g hR hT hc hsym hz hv k
  obtain ⟨d,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hf.norm.eventually_le_const (lt_add_one _))
  obtain ⟨C,hC,hb⟩ := g.bound k
  refine ⟨max (‖f‖+1) (C*d^(-(g.order:ℝ))*‖z‖*‖v‖),fun e he => ?_⟩
  rcases le_total e d with h|h
  · exact le_max_of_le_left (hh ⟨he.1,h⟩)
  refine le_max_of_le_right ((table_bound hR _ z v).trans ?_)
  have h₁ := Real.rpow_le_rpow_of_nonpos hd h (neg_nonpos.mpr (Nat.cast_nonneg g.order))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((hb e he).trans (mul_le_mul_of_nonneg_left h₁ hC)) (norm_nonneg _)) (norm_nonneg _)

theorem preheated_bound [CompleteSpace H] (hz : z ∈ orbit (time R)) (k : κ) (hd : 0 < d) :
    ∃ C ≥ (0:ℝ), ∀ e ∈ Ioc (0:ℝ) 1, ‖preheated g hR z k d e‖ ≤ C := by
  let S (e : Ioc (0:ℝ) 1) := preheated g hR z k d e
  have h (x : H) : ∃ C : ℝ, ∀ e, ‖S e x‖ ≤ C := by
    obtain ⟨C,hC⟩ := row_bounded g hR hT hc hsym hz (hc.regular _ hd x) k
    exact ⟨C,fun e => hC e e.property⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := S) h
  exact ⟨|C|,abs_nonneg _,fun e he => (hC ⟨e,he⟩).trans (le_abs_self _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
