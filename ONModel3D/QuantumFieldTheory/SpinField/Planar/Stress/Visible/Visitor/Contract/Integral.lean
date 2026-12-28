module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Single

/-!
# Differentiation through a compact shell

We differentiate only in the last magnetic slots. The integration
parameters are the unit-shell coordinates of the finite insertions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {k m : ℕ} {r : ℝ} {y : Config 2 m} {H : Config 2 k → Config 2 m → ℝ}

def Joint (r : ℝ) (H : Config 2 k → Config 2 m → ℝ) : Prop :=
  ∀ y : Config 2 m, Beyond r y → ∀ u ∈ shell k,
    ContDiffAt ℝ ∞ (fun p : Config 2 m × Config 2 k => H p.2 p.1) (y,u)

theorem Joint.integrable (h : Joint r H) (hy : Beyond r y) :
    IntegrableOn (fun u => H u y) (shell k) := by
  apply ContinuousOn.integrableOn_compact (compact_shell k)
  intro u hu
  exact ((h y hy u hu).continuousAt.comp
    (f := fun v => (y,v)) (by fun_prop)).continuousWithinAt

theorem Joint.smooth_derivative (h : Joint r H) (hy : Beyond r y)
    {u : Config 2 k} (hu : u ∈ shell k) :
    ContDiffAt ℝ ∞ (fun p : Config 2 m × Config 2 k =>
      fderiv ℝ (H p.2) p.1) (y,u) := by
  refine ContDiffAt.fderiv (n := ∞)
    (f := fun p : Config 2 m × Config 2 k => H p.2) (g := Prod.fst)
    ?_ contDiffAt_fst (by simp)
  exact (h y hy u hu).comp ((y,u),y)
    (f := fun z : (Config 2 m × Config 2 k) × Config 2 m => (z.2,z.1.2))
    (by fun_prop)

theorem Joint.act (h : Joint r H) (Δ : ℝ) (i : Fin 3) :
    Joint r (fun u => Visitor.act Δ i (H u)) := by
  intro y hy u hu
  have hd := h.smooth_derivative hy hu
  exact (hd.clm_apply ((special_smooth i).contDiffAt.comp (y,u) contDiffAt_fst)).add
    (((coefficient_smooth Δ i).contDiffAt.comp (y,u) contDiffAt_fst).mul (h y hy u hu))

theorem Joint.actions (h : Joint r H) (Δ : ℝ) (ds : List (Point 2)) :
    Joint r (fun u => Visitor.actions Δ ds (H u)) := by
  induction ds with
  | nil => exact h
  | cons b ds ih =>
    intro y hy u hu
    exact ContDiffAt.sum (s := Finset.univ) fun i _ =>
      contDiffAt_const.mul ((ih.act Δ i) y hy u hu)

theorem Joint.int_act (h : Joint r H) (hy : Beyond r y) (Δ : ℝ) (i : Fin 3) :
    Visitor.act Δ i (fun z => ∫ u in shell k, H u z) y =
      ∫ u in shell k, Visitor.act Δ i (H u) y := by
  have hK := compact_shell k
  have hu : {z : Config 2 m | Beyond r z} ∈ 𝓝 y := hy.neighborhood
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := fun z u => H u z)
    hu hK (μ := volume) hK.measure_lt_top.ne (Set.Subset.refl _)
    (fun p hp => ((h p.1 hp.1 p.2 hp.2).of_le (by simp)).contDiffWithinAt)
  have hi : IntegrableOn (fun u => fderiv ℝ (H u) y) (shell k) := by
    apply ContinuousOn.integrableOn_compact hK
    intro u hu
    exact ((h.smooth_derivative hy hu).continuousAt.comp
      (f := fun v => (y,v)) (by fun_prop)).continuousWithinAt
  have ha : IntegrableOn (fun u => fderiv ℝ (H u) y (special y i)) (shell k) :=
    (ContinuousLinearMap.apply ℝ ℝ (special y i)).integrable_comp hi
  simp only [Visitor.act, hd.fderiv, ContinuousLinearMap.integral_apply hi,
    ← integral_const_mul]
  exact (integral_add ha ((h.integrable hy).const_mul _)).symm

theorem Joint.int_differential (h : Joint r H) (hy : Beyond r y)
    (Δ : ℝ) (b : Point 2) :
    differential Δ b (fun z => ∫ u in shell k, H u z) y =
      ∫ u in shell k, differential Δ b (H u) y := by
  simp only [differential,h.int_act hy,← integral_const_mul]
  rw [integral_finsetSum]
  exact fun i _ => ((h.act Δ i).integrable hy).const_mul _

theorem Joint.int_actions (h : Joint r H) (hy : Beyond r y)
    (Δ : ℝ) (ds : List (Point 2)) :
    Visitor.actions Δ ds (fun z => ∫ u in shell k, H u z) y =
      ∫ u in shell k, Visitor.actions Δ ds (H u) y := by
  induction ds generalizing y with
  | nil => rfl
  | cons b ds ih =>
    simp only [actions_cons]
    refine (differential_congr Δ b ?_).trans ((h.actions Δ ds).int_differential hy Δ b)
    filter_upwards [hy.neighborhood] with z hz using ih hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
