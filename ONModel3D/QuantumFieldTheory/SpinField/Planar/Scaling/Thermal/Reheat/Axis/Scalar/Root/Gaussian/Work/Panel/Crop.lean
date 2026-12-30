module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Panel.Base

/-! Bound the size of a translated thermal window uniformly in the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External.Shell

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Posterior
open Stress.Fixed.Construction.Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)
open Stress.Fixed.Construction.Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)
open Response
open Selection.Observation.Estimate.Discrete.Change
open Response.Annulus (Budget)
open Equator.Trace.Source.Local.Report.External.Shell (Panel localSize Index channels)

variable {τ : ℝ}
open Stress

variable {s : Panel}

theorem Valid.relative (hs : Valid τ s) (p : Point 2) :
    ∃ q : Site, ∀ i : Grid.Net.Index s.N.k s.Q,
      Interaction.radius (s.base.pos (.inl i) - p) ≤ 100 * (s.h*s.M) →
      i.val - q ∈ Grid.Net.cells s.N.k (4*s.M) := by
  by_cases h : ∃ i : Grid.Net.Index s.N.k s.Q,
      Interaction.radius (s.base.pos (.inl i) - p) ≤ 100 * (s.h*s.M)
  · obtain ⟨j,hj⟩ := h
    refine ⟨j.val, fun i hi => ?_⟩
    have hu := (Collision.norm_le_radius _).trans hi
    have hv := (Collision.norm_le_radius _).trans hj
    rw [norm_sub_rev (s.base.pos (.inl j))] at hv
    have hd : Interaction.radius (s.base.pos (.inl i) - s.base.pos (.inl j)) ≤
        100 * (s.h * (4 * s.M)) := by
      refine (Collision.Ring.radius_le_two_norm _).trans ?_
      linarith only [hu,hv,norm_sub_le_norm_sub_add_norm_sub
        (s.base.pos (.inl i)) p (s.base.pos (.inl j))]
    change radius ((mesh s.n).val • s.N.point s.w (s.b,i.val) -
      (mesh s.n).val • s.N.point s.w (s.b,j.val)) ≤ _ at hd
    rw [← smul_sub, Response.Root.point_difference, smul_smul,
      Response.Root.length_physical hs.lattice hs.length, Stress.Geometry.radius_smul hs.fraction.le,
      mul_left_comm, mul_le_mul_iff_right₀ hs.fraction] at hd
    exact (Grid.Net.radial (by linarith only [s.N.hk] : 1 ≤ (s.N.k:ℝ))
      (by linarith only [hs.depth]) (i.val-j.val) s.w.1).mpr hd
  · exact ⟨0, fun i hi => (h ⟨i,hi⟩).elim⟩

theorem Valid.crop (hs : Valid τ s) (j : s.Label) :
    ∃ (I : Type) (_ : Fintype I) (e : I ↪ s.Label) (U : Height.Label → Grid.Table I),
      s.Crop j e U ∧ (Fintype.card (I × Fin 2) : ℝ) ≤ localSize s.N.k s.m s.M := by
  classical
  let F := Finset.univ.filter fun i =>
    Interaction.radius (s.base.pos i - s.base.pos j) ≤ 100 * (s.h*s.M)
  let e : ↥F ↪ s.Label := ⟨Subtype.val, Subtype.val_injective⟩
  have hj : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [sub_self, Stress.Geometry.interaction_radius, show radius (0 : Point 2) = 0 by simp [radius]]
    exact mul_nonneg (by norm_num) hs.width.le⟩
  let U (η : Height.Label) := Annulus.U e ⟨j,hj⟩ (s.view η)
  refine ⟨↥F, inferInstance, e, U, ?_, ?_⟩
  · intro η
    apply Annulus.U_trim (show e ⟨j,hj⟩ = j from rfl)
    rw [s.pos]
    exact fun t ht => ⟨⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩,rfl⟩
  obtain ⟨q,hq⟩ := hs.relative (s.base.pos j)
  let g : ↥F → Index s.N (4*s.M) s.m
    | ⟨.inl i, hi⟩ => .inl ⟨i.val - q, hq i (Finset.mem_filter.mp hi).2⟩
    | ⟨.inr i, _⟩ => .inr i
  have hg : Function.Injective g := by
    rintro ⟨i|i,hi⟩ ⟨k|k,hk⟩ he
    · exact Subtype.ext (congrArg Sum.inl (Subtype.ext
        (sub_left_inj.mp (congrArg Subtype.val (Sum.inl.inj he)))))
    · exact (Sum.inl_ne_inr he).elim
    · exact (Sum.inr_ne_inl he).elim
    · exact Subtype.ext (congrArg Sum.inr (Sum.inr.inj he))
  refine le_trans (le_add_of_nonneg_left zero_le_one)
    ((Price.dimension_le ⟨g,hg⟩).trans ?_)
  exact channels s.N s.m (by linarith only [hs.depth])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External.Shell
end
