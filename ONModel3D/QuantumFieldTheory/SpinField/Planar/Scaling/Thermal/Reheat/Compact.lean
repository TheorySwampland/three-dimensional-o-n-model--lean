module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Extract

/-! Joint compactness of the entire zoom orbit of a heated field.
The joint limit and its axial ratios use one and the same subsequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Stress (position)
open FirstZero.Ball (RealWord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

open Infrared (zoom)

variable {P Q : FieldLaw 2} {G F : ℝ → ℝ} {η : ℝ}

/-- The strict comparison passes to any pointwise limit in unit
distance normalization. No exponent is lost in this second limit. -/
theorem Strict.limit (h : Strict G η) {R : ℕ → ℝ} (hR : ∀ᶠ i in atTop, 0 < R i)
    (hl : ∀ t > (0 : ℝ), Tendsto (fun i => G (t * R i) / G (R i)) atTop (𝓝 (F t))) :
    F 1 = 1 ∧ Strict F η := by
  have h₁ : F 1 = 1 := by
    refine tendsto_nhds_unique (hl 1 zero_lt_one) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hR] with i hi
    rw [one_mul, div_self (h.positive _ hi).ne']
  obtain ⟨c, C, hc, hC, hg⟩ := h.growth
  have hb (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
      c * (y / x) ^ (1 + η) * F y ≤ F x ∧ F x ≤ C * (y / x) ^ (3 / 2 - η) * F y := by
    have hy := hx.trans_le hxy
    have he : ∀ᶠ i in atTop,
        c * (y / x) ^ (1 + η) * (G (y * R i) / G (R i)) ≤ G (x * R i) / G (R i) ∧
        G (x * R i) / G (R i) ≤ C * (y / x) ^ (3 / 2 - η) * (G (y * R i) / G (R i)) := by
      filter_upwards [hR] with i hi
      have hgi := hg _ _ (mul_pos hx hi) (mul_le_mul_of_nonneg_right hxy hi.le)
      rw [mul_div_mul_right _ _ hi.ne'] at hgi
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact ⟨div_le_div_of_nonneg_right hgi.1 (h.positive _ hi).le,
        div_le_div_of_nonneg_right hgi.2 (h.positive _ hi).le⟩
    exact ⟨le_of_tendsto_of_tendsto ((hl y hy).const_mul _) (hl x hx) (he.mono fun _ ht => ht.1),
      le_of_tendsto_of_tendsto (hl x hx) ((hl y hy).const_mul _) (he.mono fun _ ht => ht.2)⟩
  refine ⟨h₁, h.gap, fun x hx => ?_, c, C, hc, hC, hb⟩
  have hp : 0 < F 1 := zero_lt_one.trans_eq h₁.symm
  rcases le_total x 1 with h' | h'
  · exact lt_of_lt_of_le (by positivity) (hb x 1 hx h').1
  exact pos_of_mul_pos_right (hp.trans_le (hb 1 x zero_lt_one h').2) (by positivity)

/-- Along an arbitrary positive sequence of physical radii there is a
nondegenerate joint limit. The radii may go to either end of the orbit. -/
theorem Orbit.extract (h : Orbit P G η) {R : ℕ → ℝ} (hR : ∀ᶠ i in atTop, 0 < R i) :
    ∃ (k : ℕ → ℕ) (Q : FieldLaw 2), StrictMono k ∧
      HasFieldLimit atTop (fun j => zoom P G (R (k j))) Q ∧ IsNondegenerate Q ∧
      profile Q 1 = 1 ∧ Strict (profile Q) η ∧
      ∀ t > (0 : ℝ), Tendsto (fun j => G (t * R (k j)) / G (R (k j))) atTop (𝓝 (profile Q t)) := by
  obtain ⟨d, D, hb⟩ := h.bound
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hR
  let f (j : ℕ) := j + J
  have hf : StrictMono f := strictMono_id.add_const J
  have hp (j : ℕ) := hJ (f j) (Nat.le_add_left _ _)
  obtain ⟨l, Q, hl, hQ⟩ := Upper.extract (X := fun j => zoom P G (R (f j)))
    (fun j => (hb _ (hp j)).2)
  have hn : IsNondegenerate Q := (Lower.limit hQ fun j => (hb _ (hp (l j))).1).nondegenerate
  have he : ∀ᶠ i in atTop, 0 < (R ∘ f ∘ l) i := Eventually.of_forall fun i => hp (l i)
  have hlim (t : ℝ) (ht : 0 < t) := h.tests.ratio_limit he hQ ht
  obtain ⟨h₁, hs⟩ := h.strict.limit (F := profile Q) he hlim
  exact ⟨f ∘ l, Q, hf.comp hl, hQ, hn, h₁, hs, hlim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
