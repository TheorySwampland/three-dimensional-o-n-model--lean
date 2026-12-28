module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.History
import Mathlib.Tactic.Ring

/-! Transfer local log increments through two shadow laws to the actual
path comparison. The retained set is shared by the two true laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open scoped Classical

namespace History

variable {H : History} {τ b ε δ D : ℝ}

/-- One variation bound per replacement, under the corresponding
original law. -/
def Shield (H : History) (ε : ℝ) : Prop :=
  ∀ i < H.length,
    Switch H.law.atoms H.left (fun j => (H.step j).left) H.length i ε ∧
    Switch H.law.atoms H.right (fun j => (H.step j).right) H.length i ε

def Screen (H : History) (τ b : ℝ) : Prop :=
  ∀ i < H.length, (H.step i).joint.data.mass τ ≤ b ∧ (H.step i).prior.data.mass τ ≤ b

theorem Shield.variation_sum (h : Shield H ε) :
    variation H.law.atoms H.law.p H.p + variation H.law.atoms H.law.q H.q ≤
      H.length * (2 * ε) := by
  have hp := variation_path (ε := fun _ => ε) H.l_nonneg
    (fun i _ x hx => (H.step i).left_nonneg hx) (fun i hi => (h i hi).1)
  have hq := variation_path (ε := fun _ => ε) H.r_nonneg
    (fun i _ x hx => (H.step i).right_nonneg hx) (fun i hi => (h i hi).2)
  rw [H.l_path, H.r_path]
  exact (add_le_add hp hq).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]; ring)

/-- Pointwise inputs to the formal logarithm calculation on the selected
atoms. Both the relative error and the complement mass are absolute,
without dividing by any power of the size of the alphabet. -/
def Accurate (H : History) (τ μ E R : ℝ) : Prop :=
  ∃ g ⊆ H.good τ,
    (∑ x ∈ H.law.atoms \ g, (H.law.p x + H.law.q x) ≤ μ) ∧
    ∀ x ∈ g, 0 < H.law.p x ∧ 0 < H.law.q x ∧
      |log (H.law.p x / H.law.q x) - H.total x| ≤ E ∧
      |H.law.p x / H.law.q x - 1| ≤ R

theorem replace (h : Shield H ε) (hs : Screen H τ b)
    (hη : H.length * (2 * τ) ≤ (1:ℝ)/4) (hδ : 0 < δ) (hd : δ ≤ 1/16)
    (htv : H.length * (2 * ε) ≤ δ * D) :
    H.Accurate τ (H.length * (2*b) + 6*D) (12 * δ)
      (2 * (H.length * (2*τ) + 12*δ)) := by
  have hr (x) (hx : x ∈ H.good τ) : LocalRatio (H.p x) (H.q x) (H.length * (2*τ)) := by
    obtain ⟨hp, hq, he, hb⟩ := H.log_sum hx
    exact .inr ⟨hp, hq, he.symm ▸ hb⟩
  obtain ⟨g, hg, hm, he⟩ := common (H.subset τ) H.law.left H.law.right
    (H.bad_mass hs) hr hη hδ hd (h.variation_sum.trans htv)
  refine ⟨g, hg, hm, fun x hx => ?_⟩
  have hu := he x hx
  rw [(H.log_sum (hg hx)).2.2.1] at hu
  exact hu

theorem Accurate.mono {μ E R ν F L : ℝ} (h : H.Accurate τ μ E R)
    (hμ : μ ≤ ν) (he : E ≤ F) (hr : R ≤ L) : H.Accurate τ ν F L := by
  obtain ⟨g, hg, hm, hp⟩ := h
  refine ⟨g, hg, hm.trans hμ, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp x hx
  exact ⟨h₁, h₂, h₃.trans he, h₄.trans hr⟩

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
