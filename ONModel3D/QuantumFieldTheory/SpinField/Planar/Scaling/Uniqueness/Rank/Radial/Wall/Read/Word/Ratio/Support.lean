module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Mass.Geometry

/-! The two marked sites inherit annular separation from their
joint window even if all unmarked coefficients vanish. For a nonzero
row the same joint geometry controls both charge orientations. -/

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

open NonGaussian.Dipole (corr)

variable {p : Fin 2 → RealTest} {z : Spacing → Spacing} {a : Spacing}
    {Ω : Finset Site} {δ L : ℝ}

private theorem radius_sub (v w : Point 2) : radius (v-w) ≤ radius v + radius w := by
  change Critical.Interaction.radius (v-w) ≤ Critical.Interaction.radius v + Critical.Interaction.radius w
  rw [Collision.radius_eq_length,Collision.radius_eq_length,Collision.radius_eq_length]
  exact norm_sub_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 w)

theorem frame_support (g : Fin m → RealTest) (p : Fin 2 → RealTest)
    (hgeom : ∀ (z : Spacing → Spacing) (a s : Spacing),
      (∀ k x, price z a (image Δ s (Fin.append g p)) k x ≠ 0 →
        radius (Stress.position a x) ≤ L*s.val) ∧
      ∀ k l, k ≠ l → ∀ x y, price z a (image Δ s (Fin.append g p)) k x ≠ 0 →
        price z a (image Δ s (Fin.append g p)) l y ≠ 0 →
        δ*s.val ≤ radius (Stress.position a x - Stress.position a y))
    (y : Fin 2 → Ω) (hy : (∏ i, price z a (image Δ s p) i (y i).val) ≠ 0) :
    (δ*s.val ≤ radius (Stress.position a (y 0).val - Stress.position a (y 1).val) ∧
      radius (Stress.position a (y 0).val - Stress.position a (y 1).val) ≤ (L+L)*s.val) ∧
    ∀ x : Fin m → Ω, (∏ i, price z a (image Δ s g) i (x i).val) ≠ 0 →
      let w := Fin.append (fun i => (x i).val) (fun i => (y i).val)
      (∀ i, radius (Stress.position a (w i)) ≤ L*s.val) ∧
        ∀ i j, i ≠ j → δ*s.val ≤ radius (Stress.position a (w i) - Stress.position a (w j)) := by
  obtain ⟨h₁,h₂⟩ := hgeom z a s
  have hy' (i : Fin 2) :
      price z a (image Δ s (Fin.append g p)) (Fin.natAdd m i) (y i).val ≠ 0 := by
    simp only [price,image,Fin.append_right]
    exact fun h => hy (Finset.prod_eq_zero (Finset.mem_univ i) h)
  refine ⟨⟨h₂ _ _ (by simp) _ _ (hy' 0) (hy' 1),?_⟩,?_⟩
  · rw [add_mul]
    exact (radius_sub _ _).trans (add_le_add (h₁ _ _ (hy' 0)) (h₁ _ _ (hy' 1)))
  intro x hx w
  have hw (i : Fin (m+2)) : price z a (image Δ s (Fin.append g p)) i (w i) ≠ 0 := by
    cases i using Fin.addCases with
    | left k =>
      simp only [w,Fin.append_left,price,image]
      exact fun h => hx (Finset.prod_eq_zero (Finset.mem_univ k) h)
    | right k => simpa only [w,Fin.append_right] using hy' k
  exact ⟨fun i => h₁ i _ (hw i),fun i j hij => h₂ i j hij _ _ (hw i) (hw j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
