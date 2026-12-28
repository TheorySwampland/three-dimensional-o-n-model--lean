module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Subtract

/-!
# A lattice pair at a fixed ratio to its length

Take a fixed multiple of the length as the unit. The four-spin limits give
the continuum pair, with exactly the strength fixed by the measurement of
the current at the length of the pair.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Stress.Fixed.Gap
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {Δ C B : ℝ}
    {ξ : ℕ → Site} {v : Point 2} {κ m : ℕ}

theorem unit_at (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {a : ℕ → Spacing} (ha : Vanishing a)
    {w : Point 2} (hw : w ≠ 0) (hp : Tendsto (fun j => position (a j) (ξ j)) atTop (𝓝 w)) :
    Tendsto (fun j => (z (a j)).val ^ 2 * twoPoint ν (ξ j)) atTop
      (𝓝 (2 * radius w ^ (-2 * Δ))) := by
  have hi : Function.Injective ![(0 : Point 2), w] := by
    intro i k hik
    fin_cases i <;> fin_cases k <;> simp_all [eq_comm]
  have hx : Tendsto (fun j => position (a j) ∘ ![(0 : Site), ξ j]) atTop (𝓝 ![0, w]) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · exact tendsto_const_nhds.congr fun _ => (position_zero _).symm
    · exact hp
  have hl (i : Fin 2) := spinKernelLimit_of_conformal hν hS h 2 ![i, i] _ hi _ ha _ hx
  have hk (i : Fin 2) : K 2 ![i, i] ![0, w] = radius w ^ (-2 * Δ) := by
    refine (h.normalization i i 0 w hw.symm).trans ((ite_eq_left rfl).trans ?_)
    change radius (0 - w) ^ (-2 * Δ) = _
    rw [zero_sub, Geometry.radius_neg]
  have he := (congrArg₂ (· + ·) (hk 0) (hk 1)).trans (two_mul _).symm
  refine (((hl 0).add (hl 1)).mono_right (le_of_eq (congrArg 𝓝 he))).congr fun k => ?_
  rw [twoPoint_sum, mul_add]
  rfl

/-- The mesh at the ratio κ + 1. -/
def scale (ξ : ℕ → Site) (κ j : ℕ) : ℕ := (κ + 1) * reach (ξ j)

theorem scale_atTop (hξ : Tendsto (fun j => radius (displacement (ξ j))) atTop atTop) (κ : ℕ) :
    Tendsto (scale ξ κ) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ κ.succ_pos) (reach_atTop hξ)

theorem scale_endpoint (hξ : Tendsto (fun j => radius (displacement (ξ j))) atTop atTop)
    (hv : Tendsto (fun j => direction (ξ j)) atTop (𝓝 v)) (κ : ℕ) :
    Tendsto (fun j => position (mesh (scale ξ κ j)) (ξ j)) atTop
      (𝓝 (((κ : ℝ) + 1)⁻¹ • v)) := by
  refine ((endpoint_limit hξ hv).const_smul ((κ : ℝ) + 1)⁻¹).congr' ?_
  filter_upwards [(reach_atTop hξ).eventually_gt_atTop 0] with j hj
  have hs : 0 < scale ξ κ j := Nat.mul_pos κ.succ_pos hj
  funext i
  have hm := mesh_val hs
  simp only [position, Pi.smul_apply, smul_eq_mul, mesh_val hj, hm]
  rw [scale, Nat.cast_mul, Nat.cast_add_one, mul_inv, mul_assoc]

/-- The strength of the lattice pair in the magnetic unit. -/
theorem strength_limit (hi : Input ν S z μ M W K Δ G) (hB : SpinPairMeasurement ν K Δ C B G)
    (hξ : Tendsto (fun j => radius (displacement (ξ j))) atTop atTop)
    (hv : Tendsto (fun j => direction (ξ j)) atTop (𝓝 v)) (hv' : radius v = 1) (κ : ℕ) :
    Tendsto (fun j => (scale ξ κ j : ℝ) ^ 2 * factor ν (ξ j) /
      (z (mesh (scale ξ κ j))).val ^ 2) atTop (𝓝 (Insertion.strength Δ B (half κ).val)) := by
  have hq : 0 < (κ : ℝ) + 1 := by positivity
  have hv₀ : v ≠ 0 := by
    rintro rfl
    norm_num [radius] at hv'
  have hw : ((κ : ℝ) + 1)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero hq.ne') hv₀
  have hu := unit_at hi.free hi.raw hi.limit (mesh_vanishing.comp (scale_atTop hξ κ)) hw
    (scale_endpoint hξ hv κ)
  have hrw : radius (((κ : ℝ) + 1)⁻¹ • v) = ((κ : ℝ) + 1)⁻¹ := by
    rw [Geometry.radius_smul (inv_nonneg.mpr hq.le), hv', mul_one]
  rw [hrw] at hu
  have hne : (2 : ℝ) * ((κ : ℝ) + 1)⁻¹ ^ (-2 * Δ) ≠ 0 := by positivity
  have hr := ((reach_ratio hξ).inv₀ one_ne_zero).pow 2
  have ha := (hB.axial 0).comp (reach_atTop hξ)
  have h := (((ha.const_mul (4 * Real.pi)).mul hr).mul_const (((κ : ℝ) + 1) ^ 2)).div hu hne
  have hb := hB.positive
  have hπ := Real.pi_pos
  have hval : 4 * Real.pi * C * (1 : ℝ)⁻¹ ^ 2 * ((κ : ℝ) + 1) ^ 2 /
      (2 * ((κ : ℝ) + 1)⁻¹ ^ (-2 * Δ)) = Insertion.strength Δ B (half κ).val := by
    have h₂ : 2 * (half κ).val = ((κ : ℝ) + 1)⁻¹ := by
      change 2 * (2 * ((κ : ℝ) + 1))⁻¹ = _
      field_simp
    rw [Insertion.strength, h₂, hB.coefficient, currentCoefficient, sub_eq_add_neg,
      Real.rpow_add (inv_pos.mpr hq), show -2 * Δ = -(2 * Δ) by ring,
      Real.rpow_neg (inv_nonneg.mpr hq.le),
      show ((κ : ℝ) + 1)⁻¹ ^ (-2 : ℝ) = ((κ : ℝ) + 1) ^ 2 by
        rw [Real.rpow_neg (inv_nonneg.mpr hq.le), Real.rpow_two, inv_pow, inv_inv]]
    have hp : 0 < ((κ : ℝ) + 1)⁻¹ ^ (2 * Δ) := by positivity
    field_simp
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [hξ.eventually_gt_atTop 0, (reach_atTop hξ).eventually_gt_atTop 0]
    with j hj hj'
  have hg := Threshold.twoPoint_pos hi.free (ξ j)
  have hz := (z (mesh (scale ξ κ j))).property
  have hr' : 0 < (reach (ξ j) : ℝ) := Nat.cast_pos.mpr hj'
  have hs : (scale ξ κ j : ℝ) = ((κ : ℝ) + 1) * reach (ξ j) := by
    simp only [scale]
    push_cast
    rfl
  change 4 * Real.pi * axialCoefficient ν 0 (reach (ξ j)) *
      (radius (displacement (ξ j)) / (reach (ξ j) : ℝ))⁻¹ ^ 2 * ((κ : ℝ) + 1) ^ 2 /
      ((z (mesh (scale ξ κ j))).val ^ 2 * twoPoint ν (ξ j)) = _
  rw [factor, hs]
  have hz' : (z (mesh (scale ξ κ j))).val ≠ 0 := ne_of_gt hz
  have hj₀ := ne_of_gt hj
  field_simp

/-- The lattice pair against separated spins at a fixed ratio. -/
theorem ratio_limit (hi : Input ν S z μ M W K Δ G) (hB : SpinPairMeasurement ν K Δ C B G)
    (hξ : Tendsto (fun j => radius (displacement (ξ j))) atTop atTop)
    (hv : Tendsto (fun j => direction (ξ j)) atTop (𝓝 v)) (hv' : radius v = 1) (κ : ℕ)
    (l : Fin m → Fin 2) {y : Config 2 m}
    (hy : Function.Injective (Fin.cons 0 (Fin.cons (((κ : ℝ) + 1)⁻¹ • v) y) : Config 2 (m + 2)))
    {x : ℕ → Fin m → Site}
    (hx : Tendsto (fun j => position (mesh (scale ξ κ j)) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => (scale ξ κ j : ℝ) ^ 2 *
      pairing ν (pair ν (ξ j) 0) (spinWord z (mesh (scale ξ κ j)) l (x j))) atTop
      (𝓝 (narrow K Δ B κ v l y)) := by
  have ha : Vanishing (mesh ∘ scale ξ κ) := mesh_vanishing.comp (scale_atTop hξ κ)
  have hp : Tendsto (fun j => position (mesh (scale ξ κ j)) ∘
      (Fin.cons 0 (Fin.cons (ξ j) (x j)) : Fin (m + 2) → Site)) atTop
      (𝓝 (Fin.cons 0 (Fin.cons (((κ : ℝ) + 1)⁻¹ • v) y))) := by
    simp only [position_cons, position_zero]
    exact tendsto_const_nhds.finCons (A := fun _ : Fin (m + 2) => Point 2)
      ((scale_endpoint hξ hv κ).finCons (A := fun _ : Fin (m + 1) => Point 2) hx)
  have hk (i j : Fin 2) := spinKernelLimit_of_conformal hi.free hi.raw hi.limit (m + 2)
    (Fin.cons i (Fin.cons j l)) _ hy _ ha _ hp
  have h := (strength_limit hi hB hξ hv hv' κ).mul ((hk 0 1).sub (hk 1 0))
  have he : Insertion.ends (half κ).val v ((half κ).val • v) y =
      Fin.cons 0 (Fin.cons (((κ : ℝ) + 1)⁻¹ • v) y) := by
    have h₂ : (half κ).val + (half κ).val = ((κ : ℝ) + 1)⁻¹ := by
      rw [← two_mul]
      change 2 * (2 * ((κ : ℝ) + 1))⁻¹ = _
      field_simp
    rw [Insertion.ends, sub_self, ← add_smul, h₂]
  rw [narrow, Insertion.pair, he]
  refine h.congr fun j => ?_
  have hz' : (z (mesh (scale ξ κ j))).val ≠ 0 := (z (mesh (scale ξ κ j))).property.ne'
  have hw := spinWord_bounded z (mesh (scale ξ κ j)) l (x j)
  have hint (i i' : Fin 2) : Integrable (fun σ : SpinConfiguration 2 =>
      (σ 0).val i * (σ (ξ j)).val i' * spinWord z (mesh (scale ξ κ j)) l (x j) σ) ν.toMeasure :=
    (((coordinate_bounded 0 i).mul (coordinate_bounded (ξ j) i')).mul hw).integrable ν
  have hs (i i' : Fin 2) : (z (mesh (scale ξ κ j))).val ^ (m + 2) *
      spinMoment ν (Fin.cons i (Fin.cons i' l)) (Fin.cons 0 (Fin.cons (ξ j) (x j))) =
      (z (mesh (scale ξ κ j))).val ^ 2 * ∫ σ, (σ 0).val i * (σ (ξ j)).val i' *
        spinWord z (mesh (scale ξ κ j)) l (x j) σ ∂ν.toMeasure := by
    rw [spinMoment, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have hp : ∏ k, (σ ((Fin.cons 0 (Fin.cons (ξ j) (x j)) : Fin (m + 2) → Site) k)).val
        ((Fin.cons i (Fin.cons i' l) : Fin (m + 2) → Fin 2) k) =
        (σ 0).val i * ((σ (ξ j)).val i' * ∏ k, (σ (x j k)).val (l k)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      rfl
    have hw' : spinWord z (mesh (scale ξ κ j)) l (x j) σ =
        (z (mesh (scale ξ κ j))).val ^ m * ∏ k, (σ (x j k)).val (l k) := by
      simp only [spinWord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    refine (congrArg (_ * ·) hp).trans ?_
    change _ = (z (mesh (scale ξ κ j))).val ^ 2 * ((σ 0).val i * (σ (ξ j)).val i' *
      spinWord z (mesh (scale ξ κ j)) l (x j) σ)
    rw [hw', pow_add]
    ring
  have hf : pairing ν (pair ν (ξ j) 0) (spinWord z (mesh (scale ξ κ j)) l (x j)) =
      factor ν (ξ j) * ((∫ σ, (σ 0).val 0 * (σ (ξ j)).val 1 *
        spinWord z (mesh (scale ξ κ j)) l (x j) σ ∂ν.toMeasure) -
        ∫ σ, (σ 0).val 1 * (σ (ξ j)).val 0 *
          spinWord z (mesh (scale ξ κ j)) l (x j) σ ∂ν.toMeasure) := by
    refine Eq.trans ?_ (congrArg (factor ν (ξ j) * ·) (integral_sub (hint 0 1) (hint 1 0)))
    refine Eq.trans ?_ (integral_const_mul _ _)
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [pair_cross, cross]
    ring
  refine (congrArg₂ (fun a b => (scale ξ κ j : ℝ) ^ 2 * factor ν (ξ j) /
    (z (mesh (scale ξ κ j))).val ^ 2 * (a - b)) (hs 0 1) (hs 1 0)).trans ?_
  rw [hf, ← mul_sub, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero 2 hz'),
    mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
