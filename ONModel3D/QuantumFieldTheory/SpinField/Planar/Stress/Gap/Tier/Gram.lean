module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Chart

/-! # One and two heights in the residual reflection inequality -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {a : Space} {q : ℝ} {g : Space → ℝ}

/-- Positive definiteness along the two tangential directions. -/
def PlaneGram (f : Plane → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (w : ι → ℝ),
    0 ≤ ∑ i, ∑ j, w i * w j * f (z i - z j)

theorem Gram.finite (h : Gram a g) {ι : Type} [Fintype ι] (x : ι → Space)
    (hx : ∀ i, 0 < ⟪a, x i⟫_ℝ) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * g (x i + turn a (x j)) := by
  let e := Fintype.equivFin ι
  refine (h _ (x ∘ e.symm) (fun _ => hx _) (w ∘ e.symm)).trans_eq ?_
  exact Fintype.sum_equiv e.symm _ _ fun i => Fintype.sum_equiv e.symm _ _ fun j => rfl

namespace Chart

variable (c : Chart a)

def row (g : Space → ℝ) (t : ℝ) (z : Plane) : ℝ := g (c.pt t z)

theorem row_cont (h : Growth q g) {t : ℝ} (ht : t ≠ 0) : Continuous (c.row g t) := by
  have hpt : Continuous (c.pt t) := c.cont.comp (continuous_const.prodMk continuous_id)
  exact continuous_iff_continuousAt.mpr fun z =>
    (h.cont _ (c.ne ht z)).comp (hpt.continuousAt)

theorem row_bound (h : Growth q g) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, s ≤ |t| → ∀ z, |c.row g t z| ≤ C := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨B * (1 + s ^ (-2*q)), by positivity, fun t ht z => ?_⟩
  have hz : s ≤ ‖c.pt t z‖ := by
    apply ht.trans
    nlinarith [c.norm_sq t z, sq_nonneg ‖z‖, sq_abs t, norm_nonneg (c.pt t z)]
  exact (hb _ (norm_pos_iff.mp (hs.trans_le hz))).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right
      (Real.rpow_le_rpow_of_nonpos hs hz (by linarith [h.nonneg])) _) hB.le)

theorem row_single (h : Gram a g) {t : ℝ} (ht : 0 < t) : PlaneGram (c.row g t) := by
  intro ι _ z w
  have hh := h.finite (fun i => c.pt (t/2) (z i)) (fun i => by
    rw [c.inner_pt]; positivity) w
  simpa only [c.turn_pt, c.add, add_halves, ← sub_eq_add_neg, row] using hh

theorem row_pair (h : Gram a g) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (v : ℝ) :
    PlaneGram (fun z => c.row g (t+t) z + (2*v) * c.row g (t+s) z +
      v^2 * c.row g (s+s) z) := by
  intro ι _ z w
  let x : ι × Bool → Space := fun i => c.pt (if i.2 then s else t) (z i.1)
  let u : ι × Bool → ℝ := fun i => (if i.2 then v else 1) * w i.1
  have hx (i) : 0 < ⟪a, x i⟫_ℝ := by
    rw [show x i = _ from rfl, c.inner_pt]
    split <;> assumption
  refine (h.finite x hx u).trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
    ↓reduceIte, x, u, c.turn_pt, c.add, ← sub_eq_add_neg, row, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm s t]
  ring

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
