module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Strict.Positive
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A finite smooth partition selects a probability window at any prescribed
finer scale. Normalizing only the selected summand avoids a lower bound
on the mass of every patch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect

open Critical MeasureTheory Metric Set QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped ContDiff Manifold

variable {f g : RealTest} {x y : Point 2} {r s ε : ℝ}
    {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem select_patch (hf : IsUnitBumpAt f x r) (L : RealTest →ₗ[ℝ] ℝ)
    {c : ℝ} (hc : c < L f) (he : 0 < ε) :
    ∃ (w : Point 2) (p : RealTest), w ∈ closedBall x r ∧ IsUnitBumpAt p w ε ∧ c < L p := by
  classical
  obtain ⟨t, ht, hfin, hcov⟩ := (isCompact_closedBall x r).finite_cover_balls he
  let I := ↥hfin.toFinset
  let U (i : I) := ball i.val ε
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Point 2)
    (isClosed_closedBall : IsClosed (closedBall x r)) U (fun _ => isOpen_ball) fun y hy => by
      obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp (hcov hy)
      exact mem_iUnion.mpr ⟨⟨w, hfin.mem_toFinset.mpr hw⟩, hyw⟩
  let p (i : I) : RealTest := (hf.hasCompactSupport.mul_left (f := ⇑(φ i))).toSchwartzMap
    ((φ i).contMDiff.contDiff.mul (f.smooth ⊤))
  have hp (i : I) (v) : p i v = φ i v * f v := rfl
  have hn (i : I) (v) : 0 ≤ p i v := mul_nonneg (φ.nonneg i v) (hf.nonneg v)
  have hsum : ∑ i, p i = f := by
    apply SchwartzMap.ext
    intro v
    simp only [sum_apply, hp, ← Finset.sum_mul]
    by_cases hz : f v = 0
    · rw [hz, mul_zero]
    have h1 := φ.sum_eq_one (hf.support hz)
    rw [finsum_eq_sum_of_fintype] at h1
    rw [h1, one_mul]
  have hmass : (∑ i, ∫ v, p i v) = 1 := by
    rw [← integral_finsetSum _ (fun i _ => (p i).integrable)]
    simp only [← sum_apply, hsum, hf.mass]
  obtain ⟨i, hi⟩ : ∃ i, c * (∫ v, p i v) < L (p i) := by
    by_contra! h
    have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
    rw [← map_sum, hsum, ← Finset.mul_sum, hmass, mul_one] at hb
    exact hc.not_ge hb
  have hm : 0 < ∫ v, p i v := by
    by_cases hz : ∀ v, p i v = 0
    · rw [show p i = 0 from SchwartzMap.ext hz] at hi
      simp at hi
    obtain ⟨v, hv⟩ := not_forall.mp hz
    exact integral_pos_of_integrable_nonneg_ne_zero (p i).continuous (p i).integrable (hn i) hv
  let m := ∫ v, p i v
  refine ⟨i.val, m⁻¹ • p i, ht (hfin.mem_toFinset.mp i.property), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun v => mul_nonneg (inv_nonneg.mpr hm.le) (hn i v)
  · simp only [smul_apply, smul_eq_mul, integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  · intro v hv
    change m⁻¹ * p i v ≠ 0 at hv
    rw [hp] at hv
    exact ball_subset_closedBall (hφ i (subset_tsupport _ (left_ne_zero_of_mul
      (right_ne_zero_of_mul hv))))
  · rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]
    exact (lt_div_iff₀ hm).mpr hi

/-- Shrinking one repeated window by an arbitrary amount loses at most
a fixed factor of four in the diagonal defect. -/
theorem select_left (h : Input ν S z μ Δ) (hf : IsUnitBumpAt f x r) (hg : Window g)
    (hp : 0 < defect μ f f g g) (he : 0 < ε) :
    ∃ (w : Point 2) (p : RealTest), w ∈ closedBall x r ∧ IsUnitBumpAt p w ε ∧
      defect μ f f g g / 4 < defect μ p p g g := by
  let L : RealTest →ₗ[ℝ] ℝ :=
    { toFun := fun p => defect μ p f g g
      map_add' := fun a b => defect_add_left (hasProducts_limit h.limit) a b f g g
      map_smul' := fun a b => defect_smul_left μ a b f g g }
  obtain ⟨w, p, hw, hpf, hlt⟩ := select_patch hf L (half_lt_self hp) he
  refine ⟨w, p, hw, hpf, ?_⟩
  have hsq := (pow_lt_pow_left₀ hlt (half_pos hp).le (by decide : (2 : ℕ) ≠ 0)).trans_le
    (h.defect_sq_le hpf.hasCompactSupport hf.hasCompactSupport hg hg)
  apply lt_of_mul_lt_mul_right _ hp.le
  change (defect μ f f g g / 2)^2 < _ at hsq
  exact lt_of_eq_of_lt (by ring) hsq

/-- The centers stay in the two original closed balls. -/
theorem select_pair (h : Input ν S z μ Δ) (hf : IsUnitBumpAt f x r) (hg : IsUnitBumpAt g y s)
    (hp : 0 < defect μ f f g g) (he : 0 < ε) :
    ∃ (a b : Point 2) (p q : RealTest), a ∈ closedBall x r ∧ b ∈ closedBall y s ∧
      IsUnitBumpAt p a ε ∧ IsUnitBumpAt q b ε ∧ defect μ f f g g / 16 ≤ defect μ p p q q := by
  obtain ⟨a, p, ha, hpa, hp'⟩ := select_left h hf ⟨hg.hasCompactSupport, hg.nonneg⟩ hp he
  have hgp := (div_pos hp (by norm_num : (0 : ℝ) < 4)).trans hp'
  rw [defect_swap] at hgp
  obtain ⟨b, q, hb, hqb, hq⟩ := select_left h hg ⟨hpa.hasCompactSupport, hpa.nonneg⟩ hgp he
  refine ⟨a, b, p, q, ha, hb, hpa, hqb, ?_⟩
  rw [defect_swap μ g g, defect_swap μ q q] at hq
  linarith only [hp', hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect
