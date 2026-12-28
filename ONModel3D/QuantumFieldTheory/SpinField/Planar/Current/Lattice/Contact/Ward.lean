module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Variation
public import ONModel3D.StatisticalMechanics.GibbsLimit

/-!
# The exact Ward identity on the lattice

Rotate the spins of a Gibbs state by a compactly supported angle. The
current paired with the gradient of the angle equals the sum of the
magnetic words in which one test is replaced by its variation. This is
the lattice form of S21 (7). The supports of the angle and of the tests
may overlap in any way.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram.Infrared

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
  {F : LatticeFamily} {ξ : RealTest} {n : ℕ} {f : Fin n → SpinTest 2}

theorem pairing_eq_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : LatticeFamily)
    (a : Spacing) (hξ : HasCompactSupport ⇑ξ) (f : Fin n → SpinTest 2) :
    ∑ i, latticePairing ν F a i (gradient ξ i) f =
      ∑ b ∈ incidentBonds (angle a ξ hξ).support,
        (angle a ξ hξ (b.1 + Pi.single b.2 1) - angle a ξ hξ b.1) *
          ∫ σ, bond betaChi b.2 b.1 σ * ∏ k, F a σ (f k) ∂ν.toMeasure := by
  let g := angle a ξ hξ
  let u (b : Site × Fin 3) := (g (b.1 + Pi.single b.2 1) - g b.1) *
    ∫ σ, bond betaChi b.2 b.1 σ * ∏ k, F a σ (f k) ∂ν.toMeasure
  have he (i : Fin 3) : latticePairing ν F a i (gradient ξ i) f = ∑' x, u (x, i) :=
    tsum_congr fun x => by rw [bondAngle_gradient]; rfl
  have hz : ∀ b ∉ incidentBonds g.support, u b = 0 := by
    intro b hb
    rw [mem_incident, not_or] at hb
    have h : g (b.1 + Pi.single b.2 1) = 0 := Finsupp.notMem_support_iff.mp hb.2
    simp only [u, h, Finsupp.notMem_support_iff.mp hb.1, sub_self, zero_mul]
  have hs : Summable u := summable_of_ne_finset_zero hz
  calc
    _ = ∑ i, ∑' x, u (x, i) := Finset.sum_congr rfl fun i _ => he i
    _ = ∑' x, ∑ i, u (x, i) := (Summable.tsum_finsetSum fun i _ =>
      hs.comp_injective fun x y h => congrArg Prod.fst h).symm
    _ = ∑' b, u b := by
      rw [hs.tsum_prod]
      exact tsum_congr fun x => (tsum_fintype _).symm
    _ = _ := tsum_eq_sum hz

/-- The current paired with a gradient is the total variation of the word. -/
theorem lattice_ward (hν : IsGibbsState betaChi ν) (hF : IsLatticeField z F) (a : Spacing)
    (hξ : HasCompactSupport ⇑ξ) (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    ∑ i, latticePairing ν F a i (gradient ξ i) f =
      ∑ k, ∫ σ, ∏ j, F a σ (varied ξ f k j) ∂ν.toMeasure := by
  let g := angle a ξ hξ
  have hP := continuous_word hF a hf
  have hG (k : Fin n) := continuous_word hF a (varied_compact hf ξ k)
  have h := Stiffness.Ward.flux_identity hν generator_skew g hP
    (continuous_finsetSum Finset.univ fun k _ => hG k)
    (fun t σ => hasDerivAt_word hF hξ hf t σ)
  have hb (b : Site × Fin 3) : Continuous fun σ : SpinConfiguration 2 =>
      (g b.1 - g (b.1 + Pi.single b.2 1)) * bond betaChi b.2 b.1 σ * ∏ k, F a σ (f k) :=
    (continuous_const.mul (Stiffness.Ward.continuous_current b.2 b.1)).mul hP
  rw [integral_finsetSum _ fun k _ => Stiffness.Ward.integrable_of_continuous (hG k)] at h
  have hs : ∫ σ, Stiffness.Ward.flux betaChi Current.generator g σ *
      ∏ k, F a σ (f k) ∂ν.toMeasure =
      ∑ b ∈ incidentBonds g.support, (g b.1 - g (b.1 + Pi.single b.2 1)) *
        ∫ σ, bond betaChi b.2 b.1 σ * ∏ k, F a σ (f k) ∂ν.toMeasure := by
    have he (σ : SpinConfiguration 2) :
        Stiffness.Ward.flux betaChi Current.generator g σ * ∏ k, F a σ (f k) =
          ∑ b ∈ incidentBonds g.support, (g b.1 - g (b.1 + Pi.single b.2 1)) *
            bond betaChi b.2 b.1 σ * ∏ k, F a σ (f k) := by
      rw [Stiffness.Ward.flux, Finset.sum_mul]
      rfl
    simp only [he]
    rw [integral_finsetSum _ fun b _ => Stiffness.Ward.integrable_of_continuous (hb b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [mul_assoc, integral_const_mul]
  rw [pairing_eq_sum ν F a hξ f, ← neg_inj, ← h, hs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← neg_mul, neg_sub]

/-- The same identity in the free critical state. -/
theorem free_ward (hν : IsFreeBoundaryState betaChi ν) (hF : IsLatticeField z F) (a : Spacing)
    (hξ : HasCompactSupport ⇑ξ) (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    ∑ i, latticePairing ν F a i (gradient ξ i) f =
      ∑ k, ∫ σ, ∏ j, F a σ (varied ξ f k j) ∂ν.toMeasure :=
  lattice_ward (free_isGibbs hν) hF a hξ hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
