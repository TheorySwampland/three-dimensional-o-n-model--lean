module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Smear

/-! The rounded Kelvin trial is precisely a measured magnetic word
after changing its lattice spacing and its scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical

open Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Interaction
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window (Block Valid kelvin kelvin_acts window)
open Stress.Shear.Net.Window (radial radial_eq)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply placeTest_image)
open Thermal.Dose.Leg (Geometry)
open Thermal.Dose.Neutral.Fourier (product)
open Thermal.Infrared.Moving
open Thermal.Infrared.Moving.Kelvin
open Wall.Read (clock gain sample sample_measure vectorize)
open Wall.Read.Word (charge charge_eq Reached ladder vectorize_item item image scale reading)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {n : ℕ} {d : ℝ} {p : Ultrafilter ℕ}

private theorem place_zero (Δ : ℝ) (r : Spacing) (g : RealTest) (z : Point 2) :
    placeTest Δ r 0 g (r.val • z) = r.val ^ (Δ - 3) * g z := by
  simpa only [add_zero] using placeTest_image Δ r (0 : Point 2) g z

private theorem compose_place (Δ : ℝ) (s t : Spacing) (g : RealTest) :
    placeTest Δ s 0 (placeTest Δ t 0 g) = placeTest Δ (Dilation.mesh s t) 0 g := by
  apply SchwartzMap.ext
  intro y
  let R := Dilation.mesh s t
  obtain ⟨z,rfl⟩ := (Dilation.space R).surjective y
  change placeTest Δ s 0 (placeTest Δ t 0 g) (R.val • z) = placeTest Δ R 0 g (R.val • z)
  rw [place_zero Δ R,show R.val • z = s.val • (t.val • z) from mul_smul _ _ _,
    place_zero,place_zero]
  change _ = (s.val * t.val) ^ (Δ-3) * g z
  rw [Real.mul_rpow s.property.le t.property.le,mul_assoc]

private theorem place_component (Δ : ℝ) (r : Spacing) (i : Fin 2) (g : RealTest) :
    componentTest (N := 2) i (placeTest Δ r 0 g) =
      r.val ^ (Δ - 3) • Dilation.pull ⟨r.val⁻¹,inv_pos.mpr r.property⟩ (componentTest (N := 2) i g) := by
  apply SchwartzMap.ext
  intro z
  change placeTest Δ r 0 g z • EuclideanSpace.single i (1 : ℝ) =
    r.val ^ (Δ-3) • (g (r.val⁻¹ • z) • EuclideanSpace.single i (1 : ℝ))
  rw [placeTest_apply,sub_zero,smul_smul]
  rfl

private theorem component_scale (hS : IsRawField S) (a z r : Spacing) (Δ : ℝ)
    (σ : SpinConfiguration 2) (i : Fin 2) (g : RealTest) :
    (scaledUnit Δ r z).val * S (scaledMesh r a) σ (componentTest (N := 2) i g) =
      z.val * S a σ (componentTest (N := 2) i (placeTest Δ r 0 g)) := by
  have he : scaledMesh r a = Dilation.mesh ⟨r.val⁻¹,inv_pos.mpr r.property⟩ a :=
    Subtype.ext (div_eq_inv_mul _ _)
  rw [place_component,map_smul,smul_eq_mul,he,Dilation.raw hS]
  simp only [scaledUnit,inv_pow,Real.rpow_sub r.property,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  ring

private theorem trial_image {g : Fin n → RealTest} (hg : Valid g) (Δ : ℝ) (j : ℕ) (k : Fin n) :
    image Δ (clock j) (massWindow Δ ∘ g) k =
      placeTest Δ (beat (j+2)) 0 (kelvin (Δ/2) (g k)) := by
  have he : Dilation.mesh (clock j) Wall.quarter = beat (j+2) := by
    apply Subtype.ext
    rw [interval]
    change (clock j).val * (1/4) = (clock j).val / 4
    ring
  rw [image,Function.comp_apply,show kelvin Δ (massWindow Δ (g k)) = kelvin (Δ/2) (g k) from
    (kelvin_acts Δ).twice ((kelvin_acts _).good (Kelvin.good hg k)),compose_place,he]

theorem trial_eq (hS : IsRawField S) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i)
    (q : Fin n → Bool) {g : Fin n → RealTest} (hg : Valid g) (r : ℕ × ℕ) :
    evaluate ν u d r (smear (spacing hu r) (amplitude ν S f Q hh hu r) q (kelvin (dimension f Q/2) ∘ g)) =
      Wall.Read.Word.reading ν hS f Q hu d (item q (massWindow_valid (dimension f Q) hg)) r := by
  rw [evaluate_eq]
  let Δ := dimension f Q
  have hs : observable (smear (spacing hu r) (amplitude ν S f Q hh hu r) q (kelvin (Δ/2) ∘ g)) =
      sample ν hS f Q Δ (clock r.1) (hu r.2) (item q (massWindow_valid Δ hg)) := by
    ext σ
    rw [evaluation hS _ _ q (exterior Δ (fun _ => 0) hg).compact,
      Wall.Read.Word.scaled_sample ν hS f Q hh Δ (clock r.1) (hu r.2) q (massWindow_valid Δ hg),
      charge_eq,charge_eq]
    refine Finset.sum_congr rfl fun l _ => congrArg ((product q l).re * ·) ?_
    apply Finset.prod_congr rfl
    intro k _
    simp only [smul_apply,smul_eq_mul,Function.comp_apply,trial_image hg]
    exact component_scale hS _ _ _ Δ σ (l k) (kelvin (Δ/2) (g k))
  rw [hs,sample_measure]
  rfl

theorem trial_limit (hS : IsRawField S) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i)
    {x : Wall.Read.space Q (dimension f Q)} (hr : Reached ν hS f Q hu p d x)
    (hK : Geometry (normalizedKernel Q) (dimension f Q)) (q : Fin n → Bool)
    {g : Fin n → RealTest} (hg : Valid g) :
    Tendsto (fun r => evaluate ν u d r
      (smear (spacing hu r) (amplitude ν S f Q hh hu r) q (kelvin (dimension f Q/2) ∘ g)))
      (ladder p) (𝓝 (∫ z, moment x q z * tensor g z)) := by
  rw [Kelvin.moment hK.conformal x q hg]
  have ht := hr (item q (massWindow_valid (dimension f Q) hg))
  rw [vectorize_item hK.conformal,inner_sum] at ht
  simp only [real_inner_smul_right] at ht
  have he (l : Spin.Color n) :
      radial (normalizedKernel Q) (dimension f Q)
        ((⟨n,l,kelvin (dimension f Q/2) ∘ g⟩ : Block).invert (dimension f Q)) =
      window (magneticExtension (normalizedKernel Q)) (dimension f Q) l (massWindow (dimension f Q) ∘ g) :=
    radial_eq hK.conformal ((exterior _ l hg).valid _)
  simp only [he]
  exact ht.congr fun r => (trial_eq hS hh hu q hg r).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical
end
