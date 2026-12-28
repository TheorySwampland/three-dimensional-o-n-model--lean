module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Cells
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Definition

/-!
# The lattice pairing as an integral over cells

Expand each magnetic field as a sum over sites and colors. The pairing
of one current with n tests becomes one integral over n + 1 positions
of the sampled tests times the mixed lattice correlation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical Critical.Interaction NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open Stress (position)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
  {F : LatticeFamily} {a : Spacing} {i : Fin 3} {h : RealTest} {n : ℕ} {f : Fin n → SpinTest 2}

/-- One current and n spins with definite components. -/
def slots (i : Fin 3) (l : Fin n → Fin 2) : Fin (n + 1) → Label :=
  Fin.cons (vector i) (spin ∘ l)

/-- The current test averaged over the bond at a site. -/
def bondMean (a : Spacing) (i : Fin 3) (h : RealTest) (x : Site) : ℝ :=
  a.val⁻¹ * bondAngle a i x h

/-- The magnetic tests at the sites of a word, for one choice of colors. -/
def sample (f : Fin n → SpinTest 2) (l : Fin n → Fin 2) (x : Config 2 n) : ℝ :=
  ∏ k, f k (x k) (l k)

/-- The integrand at the sites of a word, summed over colors. -/
def term (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) (a : Spacing)
    (i : Fin 3) (h : RealTest) (f : Fin n → SpinTest 2) (p : Fin (n + 1) → Site) : ℝ :=
  ∑ l : Fin n → Fin 2, bondMean a i h (p 0) * sample f l (position a ∘ Fin.tail p) *
    latticeCorrelation ν (observable z) a (slots i l) p

theorem correlation_cons (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (a : Spacing) (i : Fin 3) (l : Fin n → Fin 2) (x : Site)
    (q : Fin n → Site) :
    latticeCorrelation ν (observable z) a (slots i l) (Fin.cons x q) =
      a.val⁻¹ ^ 2 * (z a).val ^ n *
        ∫ σ, bond betaChi i x σ * ∏ k, (σ (q k)).val (l k) ∂ν.toMeasure := by
  rw [latticeCorrelation, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h0 : observable z a (slots i l 0) (Fin.cons (α := fun _ => Site) x q 0) σ =
      a.val⁻¹ ^ 2 * bond betaChi i x σ := by
    change a.val⁻¹ ^ 2 * ∑ j, (Pi.single i 1 : Point 2) j * bond betaChi j x σ = _
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hs (k : Fin n) : observable z a (slots i l k.succ)
      (Fin.cons (α := fun _ => Site) x q k.succ) σ = (z a).val * (σ (q k)).val (l k) := by
    change (z a).val * ∑ j, (Pi.single (l k) 1 : Fin 2 → ℝ) j * (σ (q k)).val j = _
    rw [Finset.sum_eq_single (l k) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]
  dsimp only
  rw [Fin.prod_univ_succ, h0, Finset.prod_congr rfl fun k _ => hs k, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Expansion of the fields in sites and colors. -/
theorem word_eq_sum (hF : IsLatticeField z F) {s : Fin n → Finset Site}
    (hs : ∀ k, ∀ x ∉ s k, f k (position a x) = 0) (σ : SpinConfiguration 2) :
    ∏ k, F a σ (f k) = (a.val ^ 3 * (z a).val) ^ n *
      ∑ q ∈ Fintype.piFinset s, ∑ l : Fin n → Fin 2,
        sample f l (position a ∘ q) * ∏ k, (σ (q k)).val (l k) := by
  have hf (k : Fin n) : F a σ (f k) = a.val ^ 3 * (z a).val *
      ∑ x ∈ s k, ∑ c : Fin 2, f k (position a x) c * (σ x).val c := by
    rw [field_eq_sum hF (hs k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => congrArg (a.val ^ 3 * (z a).val * ·) ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [← mul_pow]
  rfl

theorem integrable_spins (i : Fin 3) (x : Site) (l : Fin n → Fin 2) (q : Fin n → Site) :
    Integrable (fun σ : SpinConfiguration 2 =>
      bond betaChi i x σ * ∏ k, (σ (q k)).val (l k)) ν.toMeasure := by
  refine StatisticalMechanics.Stiffness.Ward.integrable_product
    (StatisticalMechanics.Stiffness.Ward.continuous_current i x)
    (continuous_finsetProd _ fun k _ => ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (l k)).continuous.comp
    (StatisticalMechanics.Stiffness.Ward.continuous_site (q k))

/-- The contribution of one bond to the pairing. -/
theorem bond_eq_sum (hF : IsLatticeField z F) {s : Fin n → Finset Site}
    (hs : ∀ k, ∀ x ∉ s k, f k (position a x) = 0) (x : Site) :
    bondAngle a i x h * ∫ σ, bond betaChi i x σ * ∏ k, F a σ (f k) ∂ν.toMeasure =
      (a.val ^ 3) ^ (n + 1) * ∑ q ∈ Fintype.piFinset s, term ν z a i h f (Fin.cons x q) := by
  have ha : a.val ≠ 0 := a.property.ne'
  have he (σ : SpinConfiguration 2) : bond betaChi i x σ * ∏ k, F a σ (f k) =
      (a.val ^ 3 * (z a).val) ^ n * ∑ q ∈ Fintype.piFinset s, ∑ l : Fin n → Fin 2,
        sample f l (position a ∘ q) * (bond betaChi i x σ * ∏ k, (σ (q k)).val (l k)) := by
    rw [word_eq_sum hF hs σ, mul_left_comm, Finset.mul_sum]
    simp only [Finset.mul_sum, mul_left_comm (bond betaChi i x σ)]
  simp only [he, integral_const_mul]
  rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun l _ =>
    (integrable_spins i x l q).const_mul _, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_finsetSum _ fun l _ => (integrable_spins i x l q).const_mul _, term,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, correlation_cons, bondMean, Fin.cons_zero, Fin.tail_cons]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
