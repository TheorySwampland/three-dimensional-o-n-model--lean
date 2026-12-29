module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average.Scalar

/-! The signed permutations preserve every centered Euclidean
ball and its compact magnetic information. The physical group
average therefore uses the original localization radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry
open Meet.Restart.Tagged
open Meet.Restart.Tagged.Omit (transform)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open Recovery.Strong.Magnetic (info)
open Critical.Interaction (radius)

theorem Symmetry.radius_point (u : Space) (x : Point 2) :
    radius (point u x) = radius x := by
  rw [← matrix_point]
  exact Geometry.radius_mulVec (matrix_orthogonal u) x

theorem Symmetry.transform_info (g : Group3) {U : Set (Point 2)}
    (hu : ∀ x ∈ U, point g.1 x ∈ U) :
    @Measurable (Field 2) (Field 2) (info U) (info U) (transform g) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info U
  apply Measurable.of_eval
  intro f
  let F := Omit.spatial g.1 (Omit.internal g.2 f.val)
  let T := point g.1 '' tsupport ⇑f.val
  have hT : IsCompact T := f.property.1.image (point_linear g.1).continuous
  have hs : Function.support ⇑F ⊆ T := by
    intro x hx
    refine ⟨(point_linear g.1).symm x,subset_tsupport _ ?_,
      (point_linear g.1).apply_symm_apply x⟩
    intro hz
    apply hx
    change spin g.2 (f.val ((point_linear g.1).symm x)) = 0
    rw [hz,map_zero]
  refine Recovery.Strong.Magnetic.evaluate
    (HasCompactSupport.of_support_subset_isCompact hT hs)
    ((closure_minimal hs hT.isClosed).trans ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact hu x (f.property.2 hx)

variable {H : Field 2 → ℝ} {r : Spacing}

theorem Local.transform (h : Local r H) (g : Group3) :
    Local r (H ∘ Omit.transform g) := by
  refine ⟨h.inside.comp (Symmetry.transform_info g (fun x hx => ?_)),?_⟩
  · change radius (point g.1 x) < _
    rw [Symmetry.radius_point]
    exact hx
  obtain ⟨C,hC⟩ := h.bounded
  exact ⟨C,fun ω => hC (Omit.transform g ω)⟩

theorem Local.scalar (h : Local r H) : Local r (Field.Symmetry.scalar H) := by
  refine ⟨(Finset.measurable_sum Finset.univ
    (fun g _ => (h.transform g).inside)).const_mul _,?_⟩
  obtain ⟨C,hC⟩ := h.bounded
  refine ⟨C,fun ω => ?_⟩
  rw [Field.Symmetry.scalar,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ (Fintype.card Group3:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun g _ => hC (Omit.transform g ω)))) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
