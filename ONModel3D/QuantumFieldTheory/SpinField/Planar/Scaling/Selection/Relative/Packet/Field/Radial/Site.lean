module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! Two children at distance at least eight in fine-cell units
are separated by the concentric spheres of radii two and four.
At fixed block width one compactness bound suffices for all pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial

open Critical MeasureTheory QFTInfra.Foundation Stress
open Equator.Rigid (normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Shear.Net (localSpace)
open Current.Lattice.Unique (regionSpace_le_outer regionSpace_ball)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) {i j : Site}

abbrev cell (Q : FieldLaw 2) (i : Site) :=
  localSpace (normalizedLaw Q) (embed i) 2

theorem outside (h : 8 ≤ ‖i-j‖) :
    cell Q j ≤ exterior s (embed i) ⟨4,by norm_num⟩ := by
  unfold cell
  rw [regionSpace_ball s.regular.products s.regular s.moments]
  refine regionSpace_le_outer _ _ _ _ ?_
  intro y hy
  change Critical.Interaction.radius (y - embed j) < 2 at hy
  change (4:ℝ) < _
  refine lt_of_lt_of_le ?_ (Collision.norm_le_radius _)
  have hu := norm_sub_le_norm_sub_add_norm_sub (embed i) y (embed j)
  rw [← map_sub,embed_norm,norm_sub_rev (embed i) y] at hu
  have hv := (Collision.norm_le_radius _).trans_lt hy
  linarith only [hu,hv,h]

include s

theorem separated (I : Finset Site) (ε : ℝ) (he : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ i j : ↥I, 8 ≤ ‖i.val-j.val‖ →
      ∀ P ∈ cell Q i.val, ∀ F ∈ cell Q j.val,
        |⟪P,F⟫| ≤ ε * ‖F‖ * ‖P‖ + C * (∫ ω, |F ω| ∂(normalizedLaw Q).toMeasure) * ‖P‖ := by
  let r : Spacing := ⟨2,by norm_num⟩
  let R : Spacing := ⟨4,by norm_num⟩
  let t : Spacing := ⟨1/2,by norm_num⟩
  have hr : r.val = R.val * t.val := by norm_num [r,R,t]
  choose C hC h using fun i : ↥I => gap s (embed i.val) hr (by norm_num [t]) ε he
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),fun i j hij P hP F hF => ?_⟩
  refine (h i _ hP _ (outside s hij hF)).trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ i))
    (integral_nonneg fun _ => abs_nonneg _)) (norm_nonneg _)

theorem equal_norm (I : Finset Site) (ε : ℝ) (he : 0 < ε) :
    ∃ D ≥ (0:ℝ), ∀ i j : ↥I, 8 ≤ ‖i.val-j.val‖ →
      ∀ P ∈ cell Q i.val, ∀ F ∈ cell Q j.val, ‖F‖ = ‖P‖ →
        |⟪P,F⟫| ≤ ε * ‖P‖ ^ 2 + D * (∫ ω, |F ω| ∂(normalizedLaw Q).toMeasure) ^ 2 := by
  obtain ⟨C,hC,h⟩ := separated s I _ (half_pos he)
  refine ⟨C^2/(2*ε),by positivity,fun i j hij P hP F hF hn => ?_⟩
  refine (h i j hij _ hP _ hF).trans ?_
  rw [hn]
  let M := ∫ ω, |F ω| ∂(normalizedLaw Q).toMeasure
  have hh := sq_nonneg (ε * ‖P‖ - C * M)
  rw [div_mul_eq_mul_div (C^2),← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
end
