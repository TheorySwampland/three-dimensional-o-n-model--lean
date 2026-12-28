module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear.Weak

/-! The local special conformal current gives zero in a ball containing
no magnetic point, for any smooth cutoff in that ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

open Shear.Single (ordered)
open Fixed.Gap

variable {n : ℕ} {x : Point 2} {y : Config 2 n}

theorem fields (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hv : Conserved K₀ Δ B) : Fields (ordered K₀ Δ B) :=
  ⟨model_smooth hν hS h B, model_conserved hν hS h hv⟩

theorem localFlux_eq (hg : Fields (ordered K₀ Δ B))
    (l : Fin n → Fin 2) (hy : Function.Injective y) (g : RealTest) (a : Fin 3) :
    Visitor.localFlux (Visitor.pure K₀ Δ B) l y g a =
      localCharge (ordered K₀ Δ B) l y (fun z => specialField z a) g := by
  have he : ∀ᵐ x : Point 2, Function.Injective (Fin.cons x y) := by
    have hi : ∀ᵐ x : Point 2, ∀ j, x ≠ y j := ae_all_iff.mpr fun j => volume.ae_ne (y j)
    filter_upwards [hi] with x hx
    refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
    rintro ⟨j,hj⟩
    exact hx j hj.symm
  unfold Visitor.localFlux localCharge
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  let A : Tensor := Matrix.of fun b c => wardPartial ℝ b g x * specialField x a c
  have ha : Visitor.traction g a x = Splitting.symmetricPart A := by
    ext b c
    simp only [Visitor.traction, A, Matrix.of_apply, Splitting.symmetricPart, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  change Shear.single K₀ Δ B (Visitor.traction g a x) l (x,y) = _
  rw [← value_eq _ _ _ _ _ (Visitor.traction_symm g a x),
    ← model_pair, ha, Splitting.head_symmetric hg.stress hx, entry_expansion hg.stress l hx A]
  simp only [A, Matrix.of_apply, current, wardPartial_apply, axis, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem empty_of_fields (hg : Fields (ordered K₀ Δ B)) :
    Visitor.EmptyLaw (Visitor.pure K₀ Δ B) := by
  intro m l w hw a g p r hr hi hf
  have hb : HasCompactSupport ⇑g := by
    refine (isCompact_closedBall p r).of_isClosed_subset (isClosed_tsupport _) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (Scaling.Collision.norm_le_radius _).trans (show radius (z - p) < r from hi hz).le
  rw [localFlux_eq hg l hw]
  refine hg.local_zero l (special_smooth a) (Killing.special a) (g.smooth _) hb ?_
  intro z hz
  refine Fin.cons_injective_iff.mpr ⟨?_,hw⟩
  rintro ⟨b,rfl⟩
  exact (hf b).not_ge (show radius (w b - p) < r from hi hz).le

theorem conserved (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ) (B : ℝ) : Conserved K₀ Δ B :=
  conserved_of_tensor hν hS h B (weak_tensor hν hS h B)

theorem divergence (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (l : Fin n → Fin 2) (hd : Function.Injective (Fin.cons x y)) (b : Fin 3) :
    ∑ a, fderiv ℝ (fun p => Shear.single K₀ Δ B (part a b) l (p,y)) x (axis a) = 0 :=
  conserved hν hS h B l hd b

theorem emptyLaw (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ) (B : ℝ) :
    Visitor.EmptyLaw (Visitor.pure K₀ Δ B) :=
  empty_of_fields (fields hν hS h (conserved hν hS h B))

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
