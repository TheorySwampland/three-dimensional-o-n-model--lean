module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source.Apart

/-!
# The sum over separated tuples

The weight of a site in a window, times the number of sites, is bounded
by the unit of one spin. Hence the normalized pairing of the separated
part is at most a constant times its largest value on one tuple.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Displacement.Fold (side pair scale count M skew)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a b k : ℕ}
  {r h : ℕ → ℕ}

/-- The weight of one window, summed over its sites. -/
theorem weight_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ F W K Δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℕ in atTop, ∀ {k : ℕ} (l : Fin k → Fin 2),
      ((tuples (3 * r) l).card : ℝ) * (scale ν (3 * r))⁻¹ ^ k ≤ c ^ k * (z (mesh r)).val ^ k := by
  obtain ⟨L, hL, hu⟩ := Stress.Fixed.Gap.Screen.Approximation.unit_comparison hν hS hl
  refine ⟨13 ^ 3 * L, by positivity, ?_⟩
  filter_upwards [hu, eventually_gt_atTop 0] with r hr hr₀ k l
  have hr₁ : (0 : ℝ) < r := by exact_mod_cast hr₀
  have hw := inv_nonneg.mpr (Displacement.Fold.scale_nonneg ν (3 * r))
  have hs (i : Fin 2) : ((sites (3 * r) i).card : ℝ) * (scale ν (3 * r))⁻¹ ≤
      13 ^ 3 * L * (z (mesh r)).val := by
    have hc : ((sites (3 * r) i).card : ℝ) ≤ (13 * r) ^ 3 := by
      have h₁ : (sites (3 * r) i).card ≤ (box (2 * (3 * r))).card :=
        Finset.card_le_card fun _ hx => sites_box hx
      rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card] at h₁
      have h₂ : 2 * (2 * (3 * r)) + 1 ≤ 13 * r := by omega
      exact_mod_cast h₁.trans (Nat.pow_le_pow_left h₂ 3)
    have hm : (scale ν (3 * r))⁻¹ ≤ L * ((r : ℝ)⁻¹ ^ 3 * (z (mesh r)).val) := by
      have h₁ := (scale_inverse hν hr₀).trans hr
      rwa [Stress.Fixed.Gap.Report.scale, mesh_val hr₀] at h₁
    refine (mul_le_mul hc hm hw (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hp : (∏ i : Fin k, ((sites (3 * r) (l i)).card : ℝ) * (scale ν (3 * r))⁻¹) ≤
      ∏ _i : Fin k, 13 ^ 3 * L * (z (mesh r)).val := by
    gcongr ∏ _i : Fin k, ?_ with i
    exact hs (l i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_pow] at hp
  rw [tuples, Fintype.card_piFinset]
  push_cast
  exact hp

theorem ratio_at (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (r h : ℕ → ℕ)
    {Y Z : ℕ → Observable} {j : ℕ} (he : Y j = Z j) :
    ratio ν a b r h Y j = ratio ν a b r h Z j := by
  rw [ratio, ratio, he]

theorem ratio_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (r h : ℕ → ℕ)
    {ι : Type} (s : Finset ι) (c : ι → ℝ) (Z : ι → ℕ → Observable) (j : ℕ)
    (hZ : ∀ i ∈ s, IsBoundedObservable (Z i j)) :
    ratio ν a b r h (fun j => ∑ i ∈ s, c i • Z i j) j = ∑ i ∈ s, c i * ratio ν a b r h (Z i) j := by
  have hF := far_bounded ν a b (r j) (h j)
  have hi (i : ι) (hi : i ∈ s) := (((hZ i hi).mul hF).integrable ν).const_mul (c i)
  simp only [ratio, ← mul_div_assoc, ← Finset.sum_div, ← integral_const_mul]
  congr 1
  rw [← integral_finsetSum s hi]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem letters_bounded (z : Spacing → Spacing) (r : ℕ) (l : Fin k → Fin 2)
    (x : Fin k → Site) : IsBoundedObservable (letters z r l x) := by
  rw [letters_eq]
  refine .of_continuous (continuous_const.smul ?_)
  have hc : Continuous fun σ : SpinConfiguration 2 => ∏ i, (σ (x i)).val (l i) :=
    continuous_finsetProd _ fun i _ => Displacement.Fold.continuous_leg (l i) (x i)
  exact hc.congr fun σ => (place_apply l x σ).symm

/-- The separated part is bounded by its largest term. -/
theorem apart_ratio {c κ δ : ℝ} {j : ℕ} (l : Fin k → Fin 2) (hκ : 0 ≤ κ)
    (hw : ((tuples (3 * r j) l).card : ℝ) * (scale ν (3 * r j))⁻¹ ^ k ≤
      c ^ k * (z (mesh (r j))).val ^ k)
    (hx : ∀ x ∈ apart δ (r j) l, |ratio ν a b r h (fun i => letters z (r i) l x) j| ≤ κ) :
    |ratio ν a b r h (fun i => cloud ν (3 * r i) l (apart δ (r i) l)) j| ≤ c ^ k * κ := by
  let q := (scale ν (3 * r j))⁻¹ ^ k
  let v := (z (mesh (r j))).val ^ k
  have hv : 0 < v := pow_pos (z (mesh (r j))).property k
  have hq : 0 ≤ q := pow_nonneg (inv_nonneg.mpr (Displacement.Fold.scale_nonneg ν _)) k
  have he : cloud ν (3 * r j) l (apart δ (r j) l) =
      ∑ x ∈ apart δ (r j) l, (q / v) • letters z (r j) l x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [letters_eq, smul_smul]
    change q • place l x = (q / v * v) • place l x
    rw [div_mul_cancel₀ _ hv.ne']
  rw [ratio_at ν a b r h (Z := fun i => ∑ x ∈ apart δ (r j) l, (q / v) • letters z (r i) l x) he,
    ratio_sum ν a b r h _ (fun _ => q / v) (fun x i => letters z (r i) l x) j
      fun x _ => letters_bounded z (r j) l x]
  have hn : (0 : ℝ) ≤ q / v := div_nonneg hq hv.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => q / v * κ) fun x h₀ => ?_).trans ?_)
  · rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (hx x h₀) hn
  · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hκ
    have hc : ((apart δ (r j) l).card : ℝ) ≤ (tuples (3 * r j) l).card := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    rw [← mul_div_assoc, div_le_iff₀ hv]
    exact (mul_le_mul_of_nonneg_right hc hq).trans hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source
end
