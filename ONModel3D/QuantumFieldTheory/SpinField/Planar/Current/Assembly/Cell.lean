module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Riemann

/-!
# The Ward identity as an integral over cells

The sum over bonds is the integral of a step function. The angle enters
through the mean of its gradient along each bond, and the spectators can
be spins and currents at fixed sites.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open Lattice.Contact (gradient angle angle_apply bondMean bondAngle_gradient)
open StatisticalMechanics

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a : Spacing}
  {n : ℕ} {l : Fin n → Label} {q : Fin n → Site} {ξ : RealTest}

/-- A step function integrates to the sum of its values times the cell volume. -/
theorem integral_cell (a : Spacing) (u : Site → ℝ) {s : Finset Site}
    (hs : ∀ x ∉ s, u x = 0) :
    ∫ p : Point 2, u (Collision.cell a p) = a.val ^ 3 * ∑ x ∈ s, u x := by
  have hm (x : Site) : MeasurableSet (Critical.cell a x) :=
    Critical.measurable_translationSite a (measurableSet_singleton x)
  have hv (x : Site) : (volume : Measure (Point 2)).real (Critical.cell a x) = a.val ^ 3 := by
    rw [Measure.real_def, Critical.volume_cell]
  have he (p : Point 2) : u (Collision.cell a p) =
      ∑ x ∈ s, (Critical.cell a x).indicator (fun _ => u x) p := by
    classical
    have hi (x : Site) : p ∈ Critical.cell a x ↔ Collision.cell a p = x := Iff.rfl
    simp only [Set.indicator_apply, hi]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hs _ h
  simp only [he]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator_const _ (hm x), hv, smul_eq_mul]
  · intro x _
    refine (integrable_indicator_iff (hm x)).mpr (integrableOn_const fun h => ?_)
    have := hv x
    rw [Measure.real_def, h, ENNReal.toReal_top] at this
    exact (pow_pos a.property 3).ne this

/-- One positive bond in direction i joins the word as a first slot. -/
def headed (i : Fin 3) (l : Fin n → Label) : Fin (n + 1) → Label := Fin.cons (vector i) l

theorem correlation_headed (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (a : Spacing) (i : Fin 3) (l : Fin n → Label) (x : Site)
    (q : Fin n → Site) :
    latticeCorrelation ν (observable z) a (headed i l) (Fin.cons x q) =
      a.val⁻¹ ^ 2 * ∫ σ, bond betaChi i x σ * ∏ k, observable z a (l k) (q k) σ
        ∂ν.toMeasure := by
  rw [latticeCorrelation, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h : observable z a (vector i) x σ = a.val⁻¹ ^ 2 * bond betaChi i x σ := by
    simp [observable, vector, QFTInfra.CFT.axis, Pi.single_apply]
  dsimp only
  rw [Fin.prod_univ_succ, headed, Fin.cons_zero, Fin.cons_zero, h, mul_assoc]
  rfl

/-- The current read against the gradient of an angle, at one site. -/
def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : Spacing) (ξ : RealTest) (l : Fin n → Label) (q : Fin n → Site) (x : Site) : ℝ :=
  ∑ i, bondMean a i (gradient ξ i) x *
    latticeCorrelation ν (observable z) a (headed i l) (Fin.cons x q)

/-- The integrated reading is the variation of the spectators. -/
theorem cell_ward (hν : IsFreeBoundaryState betaChi ν) (hξ : HasCompactSupport ⇑ξ)
    (hg : ∀ k, Flat (angle a ξ hξ) (l k) (q k)) :
    ∫ p : Point 2, reading ν z a ξ l q (Collision.cell a p) =
      ∑ k, ξ (position a (q k)) * latticeCorrelation ν (observable z) a (varied l k) q := by
  let g := angle a ξ hξ
  let w (b : Site × Fin 3) : ℝ := (g (b.1 + Pi.single b.2 1) - g b.1) *
    ∫ σ, bond betaChi b.2 b.1 σ * ∏ k, observable z a (l k) (q k) σ ∂ν.toMeasure
  have ha : a.val ≠ 0 := a.property.ne'
  have hw (x : Site) (i : Fin 3) : bondMean a i (gradient ξ i) x *
      latticeCorrelation ν (observable z) a (headed i l) (Fin.cons x q) =
        (a.val ^ 3)⁻¹ * w (x, i) := by
    rw [correlation_headed, bondMean, bondAngle_gradient]
    change _ = (a.val ^ 3)⁻¹ * ((ξ (position a (x + Pi.single i 1)) - ξ (position a x)) * _)
    field_simp
  have hz : ∀ b ∉ incidentBonds g.support, w b = 0 := by
    intro b hb
    rw [mem_incident, not_or] at hb
    have h : g (b.1 + Pi.single b.2 1) = 0 := Finsupp.notMem_support_iff.mp hb.2
    simp only [w, h, Finsupp.notMem_support_iff.mp hb.1, sub_self, zero_mul]
  classical
  let s : Finset Site := (incidentBonds g.support).image Prod.fst
  have hs (x : Site) (hx : x ∉ s) : reading ν z a ξ l q x = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hw, hz (x, i) fun h => hx (Finset.mem_image_of_mem Prod.fst h), mul_zero]
  rw [integral_cell a _ hs]
  have hr (x : Site) : reading ν z a ξ l q x = (a.val ^ 3)⁻¹ * ∑ i, w (x, i) := by
    rw [reading, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hw x i
  simp only [hr]
  rw [← Finset.mul_sum, mul_inv_cancel_left₀ (pow_ne_zero 3 ha), ← Finset.sum_product']
  refine (Finset.sum_subset (fun b hb => ?_) fun b _ hb => hz b hb).symm.trans ?_
  · exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hb, Finset.mem_univ _⟩
  · exact site_ward hν hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
