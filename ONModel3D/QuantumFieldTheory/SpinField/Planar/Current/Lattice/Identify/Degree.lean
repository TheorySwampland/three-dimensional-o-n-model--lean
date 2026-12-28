module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Half

/-!
# The averaged bond against moved windows

The windows are moved away by the inverse of a small length at the
coarser spacing. At the finer spacing they are fixed windows with a small
displacement, and the averaged bond is a sum of single readings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed.Gap.Screen.Flow (array_apply card_ge)
open Current.Lattice.Bound (IsLimit)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_image)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ m : ℝ} {ρ s a b : Spacing}
    {ι : Type} {I : Finset ι} {c : ι → ℝ} {d : ι → Block} {i : Fin 3}

theorem component_smul (i : Fin (2 : ℕ+)) (r : ℝ) (f : RealTest) :
    componentTest (N := 2) i (r • f) = r • componentTest i f := by
  apply SchwartzMap.ext
  intro y
  rw [smul_apply, componentTest_apply, componentTest_apply, smul_apply,
    smul_assoc]

/-- One moved window at the two spacings. -/
theorem sampled_place (hS : IsRawField S) (z : Spacing → Spacing) (h : b.val = ρ.val * a.val)
    (hs : s.val = ρ.val⁻¹) (Δ : ℝ) (v : Point 2) (i : Fin (2 : ℕ+)) (f : RealTest)
    (σ : SpinConfiguration 2) :
    sampled z S a σ (componentTest i (placeTest Δ s v f)) =
      ((ρ.val ^ (-Δ)) / ((z b).val / (z a).val)) *
        sampled z S b σ (componentTest i (placeTest Δ one (ρ.val • v) f)) := by
  have hρ : 0 < ρ.val := ρ.property
  have hs₀ : s.val ≠ 0 := ne_of_gt s.property
  have he : placeTest Δ s v f =
      s.val ^ (Δ - 3) • Scaling.Dilation.probe ρ (placeTest Δ one (ρ.val • v) f) := by
    apply SchwartzMap.ext
    intro y
    have hy : y = s.val • (ρ.val • (y - v)) + v := by
      rw [smul_smul, hs, inv_mul_cancel₀ hρ.ne', one_smul, sub_add_cancel]
    have h₁ : placeTest Δ s v f y = s.val ^ (Δ - 3) * f (ρ.val • (y - v)) := by
      conv_lhs => rw [hy]
      exact placeTest_image Δ s v f _
    have h₂ : placeTest Δ one (ρ.val • v) f (ρ.val • y) = f (ρ.val • (y - v)) := by
      have hy' : ρ.val • y = ρ.val • (y - v) + ρ.val • v := by rw [← smul_add, sub_add_cancel]
      rw [hy']
      exact place_one Δ _ f _
    rw [h₁, smul_apply, probe_apply, h₂, smul_eq_mul]
  have hz : (z b).val ≠ 0 := ne_of_gt (z b).property
  have hz' : (z a).val ≠ 0 := ne_of_gt (z a).property
  have hp : s.val ^ (Δ - 3) = ρ.val ^ (-Δ) * ρ.val ^ 3 := by
    rw [hs, Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le, ← Real.rpow_natCast ρ.val 3,
      ← Real.rpow_add hρ]
    congr 1
    push_cast
    ring
  rw [he, component_smul, map_smul, sampled_zoom hS z h, hp, smul_eq_mul]
  field_simp

theorem value_place (hS : IsRawField S) (z : Spacing → Spacing) (h : b.val = ρ.val * a.val)
    (hs : s.val = ρ.val⁻¹) (Δ : ℝ) (v : Point 2) (g : Block) (σ : SpinConfiguration 2) :
    (g.place Δ s v).value (sampled z S a σ) =
      ((ρ.val ^ (-Δ)) / ((z b).val / (z a).val)) ^ g.n *
        (g.place Δ one (ρ.val • v)).value (sampled z S b σ) := by
  have hp (r : ℝ) (F : Fin g.n → ℝ) : ∏ j, r * F j = r ^ g.n * ∏ j, F j := by
    rw [Finset.prod_mul_distrib, Fin.prod_const]
  exact (Finset.prod_congr rfl fun j _ =>
    sampled_place hS z h hs Δ v (g.l j) (g.f j) σ).trans (hp _ _)

/-- The averaged bond against one product is a sum of single readings. -/
theorem average_sum (hS : IsRawField S) (z : Spacing → Spacing) (a b : Spacing) {g : Block}
    (hg : g.compact) (i : Fin 3) :
    (∫ σ, place (depth a) (bondSum (cubeSize a) i) σ * g.value (sampled z S b σ) ∂ν.toMeasure) =
      (cubeSize a : ℝ)⁻¹ * b.val ^ 2 *
        ∑ x ∈ box (cubeSize a), reading ν S z b g i (below (depth a) + x) := by
  have hb : b.val ≠ 0 := ne_of_gt b.property
  have hi (p : Site) : Integrable (fun σ => b.val⁻¹ ^ 2 * Current.bond betaChi i p σ *
      g.value (sampled z S b σ)) ν.toMeasure :=
    ((continuous_const.mul (bond_continuous i p)).mul
      (value_sampled hS z b hg)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp (σ : SpinConfiguration 2) : place (depth a) (bondSum (cubeSize a) i) σ =
      (cubeSize a : ℝ)⁻¹ * ∑ x ∈ box (cubeSize a), Current.bond betaChi i (below (depth a) + x) σ := by
    rw [place, bondSum, Pi.smul_apply, smul_eq_mul, array_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Current.bond, StatisticalMechanics.Stiffness.current,
      QFTInfra.LatticeMaximalCorrelation.translate, add_assoc]
  unfold reading
  rw [← integral_finsetSum _ fun x _ => hi _, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [hp, ← Finset.sum_mul, ← Finset.mul_sum]
  field_simp

/-- The averaged bond against a combination of moved windows. -/
theorem combine_sum (hS : IsRawField S) (z : Spacing → Spacing) (h : b.val = ρ.val * a.val)
    (hs : s.val = ρ.val⁻¹) (Δ : ℝ) (v : Point 2) (hd : ∀ j, (d j).compact) (i : Fin 3) :
    response ν S z (combine I c fun j => (d j).place Δ s v) a i =
      (cubeSize a : ℝ)⁻¹ * b.val ^ 2 * ∑ x ∈ box (cubeSize a), ∑ j ∈ I,
        c j * ((ρ.val ^ (-Δ)) / ((z b).val / (z a).val)) ^ (d j).n *
          reading ν S z b ((d j).place Δ one (ρ.val • v)) i (below (depth a) + x) := by
  have hX := (bondSum_continuous (cubeSize a) i)
  have hp : Continuous (place (depth a) (bondSum (cubeSize a) i)) :=
    hX.comp (continuous_pi fun _ => continuous_apply _)
  have hc (j) : ((d j).place Δ one (ρ.val • v)).compact := (hd j).place Δ one _
  have hi (j : ι) : Integrable (fun σ => place (depth a) (bondSum (cubeSize a) i) σ *
      ((d j).place Δ one (ρ.val • v)).value (sampled z S b σ)) ν.toMeasure :=
    (hp.mul (value_sampled hS z b (hc j))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinConfiguration 2) : place (depth a) (bondSum (cubeSize a) i) σ *
      combine I c (fun j => (d j).place Δ s v) (sampled z S a σ) =
      ∑ j ∈ I, c j * ((ρ.val ^ (-Δ)) / ((z b).val / (z a).val)) ^ (d j).n *
        (place (depth a) (bondSum (cubeSize a) i) σ *
          ((d j).place Δ one (ρ.val • v)).value (sampled z S b σ)) := by
    rw [combine, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [value_place hS z h hs]
    ring
  rw [response]
  simp only [he]
  rw [integral_finsetSum _ fun j _ => (hi j).const_mul _, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, average_sum hS z a b (hc j), ← Finset.mul_sum]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
