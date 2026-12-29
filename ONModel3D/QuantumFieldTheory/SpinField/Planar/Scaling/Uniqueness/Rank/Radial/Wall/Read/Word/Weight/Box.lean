module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Mass.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Weight.Row.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Uniform control of each site price and support after both changes
of window. The measure carries all dependence on the mesh volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical MeasureTheory Filter
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

open Stress.Geometry (radius_smul)


theorem cell_bound (_hg : Valid g) (Δ : ℝ) {J : ℝ} (hJ : 0 < J) :
    ∃ M : ℝ, 0 < M ∧ ∀ (z : Spacing → Spacing) (a s : Spacing)
      (i : Fin m) (x : ↥(boxAt s a J)),
      price z a (image Δ s g) i x.val ≤ (z a).val * s.val ^ Δ * (M * unitWeight s a J x) := by
  let G (i) := placeTest Δ quarter 0 (kelvin Δ (g i))
  obtain ⟨C,hC⟩ := Finite.exists_le (fun i => SchwartzMap.seminorm ℝ 0 0 (G i))
  refine ⟨(|C|+1)*(2*J+3)^3,by positivity,fun z a s i x => ?_⟩
  let y := (Dilation.space s).symm (OrderedPhase.samplePoint (inverseMesh a) x.val - 0)
  have hg' : G i y ≤ |C|+1 :=
    (le_abs_self _).trans ((SchwartzMap.norm_le_seminorm ℝ (G i) y).trans
      ((hC i).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))))
  have hs : 0 < s.val := s.property
  have ha : 0 < a.val := a.property
  have hz : 0 < (z a).val := (z a).property
  rw [price,image,placeTest_apply,unitWeight,Real.rpow_sub hs,Real.rpow_ofNat]
  change a.val^3 * (z a).val * (s.val ^ Δ / s.val^3 * G i y) ≤ _
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hg' (by positivity :
    0 ≤ a.val^3 * (z a).val * (s.val ^ Δ / s.val^3))).trans ?_
  exact le_of_eq (by field_simp)

theorem coverage (hg : Valid g) (Δ : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ J : ℝ, L ≤ J → ∀ a s : Spacing,
      Covers a (image Δ s g) (boxAt s a J) := by
  obtain ⟨δ,L,_,hL,hw⟩ := geometry hg Δ
  refine ⟨L,hL,fun J hJ a s i x hx => ?_⟩
  by_contra hh
  have hp : price id a (image Δ s g) i x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ a.property.ne') a.property.ne') hh
  have hb := ((Collision.norm_le_radius _).trans ((hw id a s).1 i x hp)).trans
    (mul_le_mul_of_nonneg_right hJ s.property.le)
  have he : ‖Stress.position a x‖ = a.val * ‖x‖ := norm_sample_site a x
  rw [he,mul_comm a.val] at hb
  exact hx (mem_box_norm.mpr (((le_div_iff₀ a.property).mpr hb).trans (Nat.le_ceil _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
