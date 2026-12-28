module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.LatticeCorrelation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The lattice Ward identity in a mixed word

Rotate the spins by an angle that is constant on every bond carrying a
current of the word. The bond currents do not change, and each spin
contributes its variation times the angle at its site.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Lattice.Contact (rotation generator_skew)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram.Infrared
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a : Spacing}
  {n : ℕ} {l : Fin n → Label} {x : Fin n → Site} {g : Site →₀ ℝ}

/-- The angle does not change along the bonds that carry the currents of the word. -/
def Flat (g : Site →₀ ℝ) (l : Label) (x : Site) : Prop :=
  ∀ u : Point 2, l = .inr ((), u) → ∀ i : Fin 3, g (x + Pi.single i 1) = g x

theorem generator_zero (v : SpinSpace 2) : Current.generator v 0 = -v 1 := by
  change v 0 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 -
    v 1 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = -v 1
  simp

theorem generator_one (v : SpinSpace 2) : Current.generator v 1 = v 0 := by
  change v 0 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 -
    v 1 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = v 0
  simp

theorem hasDerivAt_component (g : Site →₀ ℝ) (x : Site) (t : ℝ) (σ : SpinConfiguration 2)
    (i : Fin 2) : HasDerivAt (fun r => (flow rotation g r σ x).val i)
      (g x * Current.generator (flow rotation g t σ x).val i) t := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_flow rotation g t σ x)
  exact h

theorem hasDerivAt_bond {x₀ : Site} (hg : ∀ i : Fin 3, g (x₀ + Pi.single i 1) = g x₀) (i : Fin 3) (t : ℝ)
    (σ : SpinConfiguration 2) :
    HasDerivAt (fun r => bond betaChi i x₀ (flow rotation g r σ)) 0 t := by
  have h₁ : HasDerivAt (fun r => Current.generator (flow rotation g r σ x₀).val)
      (Current.generator (g x₀ • rotation.op (flow rotation g t σ x₀).val)) t :=
    Current.generator.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_flow rotation g t σ x₀)
  have h₂ := hasDerivAt_flow rotation g t σ (x₀ + Pi.single i 1)
  refine ((HasDerivAt.inner ℝ h₁ h₂).const_mul betaChi).congr_deriv ?_
  rw [hg i]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [show rotation.op = Current.generator from rfl,
    Stiffness.Ward.skew_inner generator_skew (Current.generator _)]
  ring

/-- The derivative of one observable is its variation times the angle. -/
theorem hasDerivAt_observable (l : Label) (x : Site) (hg : Flat g l x) (t : ℝ)
    (σ : SpinConfiguration 2) :
    HasDerivAt (fun r => observable z a l x (flow rotation g r σ))
      (g x * observable z a (vary l) x (flow rotation g t σ)) t := by
  rcases l with v | ⟨⟨⟩, u⟩
  · let s := flow rotation g t σ x
    have h₀ : HasDerivAt (fun r => (flow rotation g r σ x).val 0) (g x * -s.val 1) t := by
      rw [← generator_zero]
      exact hasDerivAt_component g x t σ 0
    have h₁ : HasDerivAt (fun r => (flow rotation g r σ x).val 1) (g x * s.val 0) t := by
      rw [← generator_one]
      exact hasDerivAt_component g x t σ 1
    have h := ((h₀.const_mul (v 0)).add (h₁.const_mul (v 1))).const_mul (z a).val
    refine (h.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
    · exact congrArg _ (Fin.sum_univ_two _)
    · have hs : (∑ i : Fin 2, (![v 1, -v 0] : SpinVector) i * s.val i) =
          v 1 * s.val 0 + -v 0 * s.val 1 := Fin.sum_univ_two _
      change _ = g x * ((z a).val * ∑ i : Fin 2, (![v 1, -v 0] : SpinVector) i * s.val i)
      rw [hs]
      ring
  · have h := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hasDerivAt_bond (hg u rfl) i t σ).const_mul (u i)).const_mul (a.val⁻¹ ^ 2)
    refine h.congr_deriv ?_
    simp [vary, observable]

theorem continuous_observable (z : Spacing → Spacing) (a : Spacing) (l : Label) (x : Site) :
    Continuous fun σ : SpinConfiguration 2 => observable z a l x σ := by
  rcases l with v | ⟨⟨⟩, u⟩
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (Stiffness.Ward.continuous_site x)))
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul
      (Stiffness.Ward.continuous_current i x))

theorem continuous_word (z : Spacing → Spacing) (a : Spacing) (l : Fin n → Label)
    (x : Fin n → Site) :
    Continuous fun σ : SpinConfiguration 2 => ∏ k, observable z a (l k) (x k) σ :=
  continuous_finsetProd _ fun k _ => continuous_observable z a (l k) (x k)

/-- Change one label of the word to its variation. -/
def varied (l : Fin n → Label) (k : Fin n) : Fin n → Label := Function.update l k (vary (l k))

theorem hasDerivAt_word (hg : ∀ k, Flat g (l k) (x k)) (t : ℝ) (σ : SpinConfiguration 2) :
    HasDerivAt (fun r => ∏ k, observable z a (l k) (x k) (flow rotation g r σ))
      (∑ k, g (x k) * ∏ j, observable z a (varied l k j) (x j) (flow rotation g t σ)) t := by
  refine (HasDerivAt.fun_finsetProd fun k _ =>
    hasDerivAt_observable (l k) (x k) (hg k) t σ).congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), smul_eq_mul, varied,
    Function.update_self, mul_comm, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The current through the level sets of the angle is the enclosed variation. -/
theorem site_ward (hν : IsFreeBoundaryState betaChi ν) (hg : ∀ k, Flat g (l k) (x k)) :
    ∑ b ∈ incidentBonds g.support, (g (b.1 + Pi.single b.2 1) - g b.1) *
        ∫ σ, bond betaChi b.2 b.1 σ * ∏ k, observable z a (l k) (x k) σ ∂ν.toMeasure =
      ∑ k, g (x k) * latticeCorrelation ν (observable z) a (varied l k) x := by
  have hP := continuous_word z a l x
  have hG (k : Fin n) := (continuous_word z a (varied l k) x).const_mul (g (x k))
  have h := Stiffness.Ward.flux_identity (free_isGibbs hν) generator_skew g hP
    (continuous_finsetSum Finset.univ fun k _ => hG k) (fun t σ => hasDerivAt_word hg t σ)
  rw [integral_finsetSum _ fun k _ => Stiffness.Ward.integrable_of_continuous (hG k)] at h
  simp only [integral_const_mul] at h
  have hb (b : Site × Fin 3) : Continuous fun σ : SpinConfiguration 2 =>
      (g b.1 - g (b.1 + Pi.single b.2 1)) * bond betaChi b.2 b.1 σ *
        ∏ k, observable z a (l k) (x k) σ :=
    (continuous_const.mul (Stiffness.Ward.continuous_current b.2 b.1)).mul hP
  have hs : ∫ σ, Stiffness.Ward.flux betaChi Current.generator g σ *
      ∏ k, observable z a (l k) (x k) σ ∂ν.toMeasure =
      ∑ b ∈ incidentBonds g.support, (g b.1 - g (b.1 + Pi.single b.2 1)) *
        ∫ σ, bond betaChi b.2 b.1 σ * ∏ k, observable z a (l k) (x k) σ ∂ν.toMeasure := by
    have he (σ : SpinConfiguration 2) :
        Stiffness.Ward.flux betaChi Current.generator g σ *
          ∏ k, observable z a (l k) (x k) σ =
          ∑ b ∈ incidentBonds g.support, (g b.1 - g (b.1 + Pi.single b.2 1)) *
            bond betaChi b.2 b.1 σ * ∏ k, observable z a (l k) (x k) σ := by
      rw [Stiffness.Ward.flux, Finset.sum_mul]
      rfl
    simp only [he]
    rw [integral_finsetSum _ fun b _ => Stiffness.Ward.integrable_of_continuous (hb b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [mul_assoc, integral_const_mul]
  rw [hs] at h
  change _ = ∑ k, g (x k) * ∫ σ, ∏ j, observable z a (varied l k j) (x j) σ ∂ν.toMeasure
  rw [← neg_inj, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← neg_mul, neg_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
