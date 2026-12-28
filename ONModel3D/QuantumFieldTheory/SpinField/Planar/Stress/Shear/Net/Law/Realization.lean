module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Average

/-! Real-valued formulas and their local vectors agree almost surely.
Finite sums and scalar coefficients are taken before lifting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation

open scoped Classical in
def lift (μ : FieldLaw 2) (X : Field 2 → ℝ) : Space μ :=
  if h : MemLp X 2 μ.toMeasure then h.toLp _ else 0

def Realizes (μ : FieldLaw 2) (x : Point 2) (r C : ℝ) (X : Field 2 → ℝ) : Prop :=
  ∃ Y : Space μ, (∀ᵐ ω ∂μ.toMeasure, Y ω = X ω) ∧ Y ∈ localSpace μ x r ∧ ‖Y‖ ≤ C

variable {μ : FieldLaw 2} {x : Point 2} {r C D : ℝ} {X Z : Field 2 → ℝ}

theorem lift_eq {Y : Space μ} (he : ∀ᵐ ω ∂μ.toMeasure, Y ω = X ω) :
    lift μ X = Y := by
  have hm : MemLp X 2 μ.toMeasure := (Lp.memLp Y).ae_eq he
  rw [lift, dite_eq_left hm]
  apply Lp.ext
  filter_upwards [he, hm.coeFn_toLp] with ω hω ht
  exact ht.trans hω.symm

namespace Realizes

theorem properties (h : Realizes μ x r C X) :
    (∀ᵐ ω ∂μ.toMeasure, lift μ X ω = X ω) ∧ lift μ X ∈ localSpace μ x r ∧ ‖lift μ X‖ ≤ C := by
  obtain ⟨Y,he,hy,hb⟩ := h
  rw [lift_eq he]
  exact ⟨he,hy,hb⟩

theorem memLp (h : Realizes μ x r C X) : MemLp X 2 μ.toMeasure :=
  (Lp.memLp (lift μ X)).ae_eq h.properties.1

theorem mono (h : Realizes μ x r C X) (hb : C ≤ D) : Realizes μ x r D X := by
  obtain ⟨Y,he,hy,hv⟩ := h
  exact ⟨Y,he,hy,hv.trans hb⟩

theorem zero (hc : 0 ≤ C) : Realizes μ x r C (fun _ => 0) :=
  ⟨0,Lp.coeFn_zero _ _ _,Submodule.zero_mem _,(norm_zero).le.trans hc⟩

theorem add (h : Realizes μ x r C X) (g : Realizes μ x r D Z) :
    Realizes μ x r (C+D) (fun ω => X ω + Z ω) := by
  obtain ⟨Y,he,hy,hb⟩ := h
  obtain ⟨W,hh,hw,hd⟩ := g
  refine ⟨Y+W,?_, Submodule.add_mem _ hy hw, (norm_add_le _ _).trans (add_le_add hb hd)⟩
  filter_upwards [he,hh,Lp.coeFn_add Y W] with ω hω hu hv
  rw [hv, Pi.add_apply, hω, hu]

theorem mul {a : ℝ} (h : Realizes μ x r C X) (ha : |a| ≤ D) :
    Realizes μ x r (D*C) (fun ω => a * X ω) := by
  obtain ⟨Y,he,hy,hb⟩ := h
  refine ⟨a • Y,?_,Submodule.smul_mem _ _ hy,?_⟩
  · filter_upwards [he,Lp.coeFn_smul a Y] with ω hω hv
    rw [hv,Pi.smul_apply,hω,smul_eq_mul]
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ha hb (norm_nonneg _) ((abs_nonneg _).trans ha)

theorem sum {J : Type} [Fintype J] {W : J → Field 2 → ℝ}
    (h : ∀ j, Realizes μ x r C (W j)) :
    Realizes μ x r (Fintype.card J * C) (fun ω => ∑ j, W j ω) := by
  let Y := fun j => lift μ (W j)
  have hy (j) := (h j).properties
  have he : ∀ᵐ ω ∂μ.toMeasure, ∀ j, Y j ω = W j ω :=
    ae_all_iff.mpr fun j => (hy j).1
  refine ⟨∑ j, Y j, ?_, Submodule.sum_mem _ (fun j _ => (hy j).2.1), ?_⟩
  · filter_upwards [he,Lp.coeFn_finsetSum Finset.univ Y] with ω hω hv
    rw [hv,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hω j
  · refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
      (fun j _ => (hy j).2.2)) ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem centered (h : Realizes μ x r C X) :
    Realizes μ x r C (fun ω => X ω - ∫ τ, X τ ∂μ.toMeasure) := by
  obtain ⟨Y,he,hy,hb⟩ := h
  refine ⟨center Y,?_,center_mem hy,(center_norm Y).trans hb⟩
  filter_upwards [he,center_ae Y] with ω hω hv
  rw [hv,hω,integral_congr_ae he]

end Realizes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
