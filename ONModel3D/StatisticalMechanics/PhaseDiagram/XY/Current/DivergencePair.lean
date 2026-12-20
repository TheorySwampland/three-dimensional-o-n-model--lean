module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceSector
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelPair
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Both colours, including nonzero divergence sectors, on the same space
of numbered configurations. The projection to the two counts has finite
fibres. Summing the uniform weight over each fibre recovers the two
independent factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory
open scoped InnerProductSpace

variable {E : Type}

def readCounts (c : Colour) (u : E → BondTape) (a : Arrow E) : ℕ :=
  tally (u a.1) (c,a.2)

theorem joint_readCounts (u : E → BondTape) (e : E) :
    joint (readCounts .red u) (readCounts .blue u) e = tally (u e) := by
  funext i
  rcases i with ⟨c,b⟩
  cases c <;> rfl

theorem readCounts_total (u : E → BondTape) (e : E) :
    count (readCounts .red u) e + count (readCounts .blue u) e = (u e).1 := by
  rw [← sum_joint,joint_readCounts]
  exact sum_counts (u e).2

theorem readCounts_red_tag (r b : Arrow E → ℕ) (t : ∀ e, Fibre (joint r b e)) :
    readCounts .red (fun e => tag (t e)) = r := by
  funext a
  rw [readCounts,tally_tag]
  rfl

theorem readCounts_blue_tag (r b : Arrow E → ℕ) (t : ∀ e, Fibre (joint r b e)) :
    readCounts .blue (fun e => tag (t e)) = b := by
  funext a
  rw [readCounts,tally_tag]
  rfl

/-- Reading the two counts and then retaining their compatible numbering
loses no information, even when the edge set is infinite. -/
def tagEquiv (E : Type) :
    (Σ p : (Arrow E → ℕ) × (Arrow E → ℕ), ∀ e, Fibre (joint p.1 p.2 e)) ≃ (E → BondTape) := by
  refine Equiv.ofBijective (fun s e => tag (s.2 e)) ⟨?_,?_⟩
  · rintro ⟨⟨r,b⟩,t⟩ ⟨⟨r',b'⟩,t'⟩ h
    change (fun e => tag (t e)) = fun e => tag (t' e) at h
    have hr : r = r' := by rw [← readCounts_red_tag r b t,h,readCounts_red_tag]
    have hb : b = b' := by rw [← readCounts_blue_tag r b t,h,readCounts_blue_tag]
    subst r'
    subst b'
    have ht : t = t' := funext fun e => tag_injective (congrFun h e)
    rw [ht]
  · intro u
    let r := readCounts .red u
    let b := readCounts .blue u
    have h (e : E) : ∃ t : Fibre (joint r b e), tag t = u e :=
      (mem_range_tag _ _).mpr (joint_readCounts u e).symm
    choose t ht using h
    exact ⟨⟨(r,b),t⟩,funext ht⟩

variable {Λ : Finset Site} {β : ℝ}

open scoped Classical in
/-- Only the total multiplicity enters the weight of a given assignment.
The two pointwise constraints and the blue boundary condition select the sector. -/
def numberedMass (β : ℝ) (Λ : Finset Site) (d g : ↥Λ → ℤ)
    (u : ↥(incidentBonds Λ) → BondTape) : ℝ :=
  if (∀ x : ↥Λ, divergence (extendCounts Λ (readCounts .red u)) x.val = d x) ∧
      (∀ x : ↥Λ, divergence (extendCounts Λ (readCounts .blue u)) x.val = g x) ∧
      BlueInside (readCounts .blue u) then
    weight (fun _ => β/2) (fun e => (u e).1) /
      (partition (bondCharge Λ) (interaction .red β Λ) 1 *
        partition (bondCharge Λ) (interaction .blue β Λ) 1)
  else 0

theorem numberedMass_nonneg (hβ : 0 ≤ β) (d g : ↥Λ → ℤ)
    (u : ↥(incidentBonds Λ) → BondTape) : 0 ≤ numberedMass β Λ d g u := by
  unfold numberedMass
  split
  · exact div_nonneg (weight_nonneg (fun _ => div_nonneg hβ zero_le_two) _)
      (mul_nonneg (partition_pos _ _ _).le (partition_pos _ _ _).le)
  · exact le_rfl

theorem numberedMass_tag (β : ℝ) (d g : ↥Λ → ℤ) (r b : Multiplicity Λ)
    (t : ∀ e, Fibre (joint r b e)) :
    numberedMass β Λ d g (fun e => tag (t e)) =
      divergenceMass .red β Λ d r * divergenceMass .blue β Λ g b *
        (independent (joint r b)).toMeasure.real {t} := by
  rw [← mass_neg_integerCharge,← mass_neg_integerCharge,box_mass]
  have ht (e) : (tag (t e)).1 = count r e + count b e := sum_joint r b e
  unfold numberedMass
  rw [readCounts_red_tag r b t,readCounts_blue_tag r b t,
    neg_insertion_iff_divergence r d,neg_insertion_iff_divergence b g]
  simp only [ht]
  split <;> rfl

theorem sum_numberedMass_tag (β : ℝ) (d g : ↥Λ → ℤ) (r b : Multiplicity Λ) :
    (∑ t : ∀ e, Fibre (joint r b e), numberedMass β Λ d g (fun e => tag (t e))) =
      divergenceMass .red β Λ d r * divergenceMass .blue β Λ g b := by
  simp only [numberedMass_tag,← Finset.mul_sum,sum_measureReal_singleton,Finset.coe_univ,
    probReal_univ,mul_one]

theorem hasSum_numberedMass (hβ : 0 ≤ β) {d g : ↥Λ → ℤ} {s v : ℝ}
    (hr : HasSum (divergenceMass .red β Λ d) s)
    (hb : HasSum (divergenceMass .blue β Λ g) v) :
    HasSum (numberedMass β Λ d g) (s*v) := by
  let f := numberedMass β Λ d g ∘ tagEquiv ↥(incidentBonds Λ)
  have hp := hr.mul hb (hr.summable.mul_of_nonneg hb.summable
    (divergenceMass_nonneg .red hβ d) (divergenceMass_nonneg .blue hβ g))
  have hs (p : Multiplicity Λ × Multiplicity Λ) :
      HasSum (fun t => f ⟨p,t⟩)
        (divergenceMass .red β Λ d p.1 * divergenceMass .blue β Λ g p.2) := by
    rw [← sum_numberedMass_tag]
    exact hasSum_fintype _
  apply (tagEquiv ↥(incidentBonds Λ)).hasSum_iff.mp
  apply hp.sigma_of_hasSum hs
  refine (summable_sigma_of_nonneg (f := f) (fun _ => numberedMass_nonneg hβ d g _)).mpr
    ⟨fun p => (hs p).summable,?_⟩
  exact hp.summable.congr (fun p => (hs p).tsum_eq.symm)

theorem hasSum_numberedMass_zero (hβ : 0 ≤ β) (Λ : Finset Site) :
    HasSum (numberedMass β Λ 0 0) 1 := by
  simpa only [mul_one] using hasSum_numberedMass hβ (hasSum_divergenceMass_zero .red β Λ)
    (hasSum_divergenceMass_zero .blue β Λ)

theorem hasSum_numberedMass_site (hβ : 0 ≤ β) (x : ↥Λ) (n : ℕ) :
    HasSum (numberedMass β Λ (Pi.single x (n : ℤ)) 0)
      (moment (plusLaw β Λ) (siteCharge x.val ^ n)).re := by
  simpa only [mul_one,spinLaw] using hasSum_numberedMass hβ
    (hasSum_divergenceMass_site .red β x n) (hasSum_divergenceMass_zero .blue β Λ)

theorem hasSum_numberedMass_dipole (hβ : 0 ≤ β) (x y : ↥Λ) :
    HasSum (numberedMass β Λ (dipole x y) (dipole x y))
      ((∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(plusLaw β Λ).toMeasure) *
       (∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(freeLaw β Λ).toMeasure)) :=
  hasSum_numberedMass hβ (hasSum_divergenceMass_dipole .red β x y)
    (hasSum_divergenceMass_dipole .blue β x y)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
