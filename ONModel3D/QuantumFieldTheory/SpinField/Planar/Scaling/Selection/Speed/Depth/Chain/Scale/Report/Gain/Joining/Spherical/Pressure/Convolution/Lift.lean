module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Cutoff

/-! All mesh layers are read in one algebra at a common cutoff. Repricing
commutes with finite graph assembly, including the chosen chart labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Function

variable (M : Model F) (hs : 0 < s) (r : ℝ)

def lift : N Graph →ₗ[ℝ] Space M r := (project M r).comp (reprice M hs r).toLinearMap

theorem lift_raw_eq (g : Graph) : lift M hs r (M.raw s g) = project M r (M.raw r g) :=
  congrArg (project M r) (reprice_raw M hs r g)

theorem lift_unit : lift M hs r (M.raw s vacuum) = 1 :=
  (lift_raw_eq M hs r vacuum).trans (project_unit M r)

theorem lift_tested (T : Table.Map Graph) (hT : Symmetric M r T) (v : Space M r) :
    Tested (fun x => read M r T hT (lift M hs r x * v)) := by
  obtain ⟨w,rfl⟩ := surjective M r v
  exact ((combine_left M r w).comp (reprice_pull M hs r)) T

theorem lift_equal {f g : N Graph → N Graph} (hf : Pulls f) (hg : Pulls g)
    (h : ∀ t, project M r (f (M.raw s t)) = project M r (g (M.raw s t))) (x : N Graph) :
    project M r (f x) = project M r (g x) := by
  refine (project_eq M r).mpr fun T ht => ?_
  exact congrFun (test_raw M s (hf T) (hg T) fun t => (project_eq M r).mp (h t) T ht) x

variable {J : Type} [Fintype J] [Nonempty J]

theorem lift_collect (x : J → N Graph) :
    lift M hs r (M.collect s J x) = ∏ j, lift M hs r (x j) := by
  refine by_slots M s (fun _ _ => True)
    (fun y => lift M hs r (M.collect s J y) = ∏ j, lift M hs r (y j))
    x ?_ ?_
  · intro y i h
    obtain ⟨v,hv⟩ := surjective M r (∏ j ∈ univ.erase i, lift M hs r (y j))
    have he (z : N Graph) : (∏ j, lift M hs r (update y i z j)) =
        project M r (combine M r (reprice M hs r z) v) := by
      rw [project_product,hv,← mul_prod_erase _ _ (mem_univ i),update_self]
      refine congrArg (lift M hs r z * ·) (prod_congr rfl fun j hj => ?_)
      rw [update_of_ne (mem_erase.mp hj).1]
    rw [he]
    exact lift_equal (s := s) M r ((reprice_pull M hs r).comp (collect_pull M s y i))
      ((combine_left M r v).comp (reprice_pull M hs r))
      (fun g => (h g trivial).trans (he _)) (x i)
  intro g _
  rw [M.collect_raw]
  simp_rw [lift_raw_eq]
  exact (congrArg (project M r) (M.collect_raw r g).symm).trans (atom_product M r g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
