module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Band

/-!
# Separation for successive positive widths

The radius of the outer annulus is denoted by `r`. All points
inserted there lie strictly between the outer limit for the previous
annulus and the inner limit for the remaining spectators.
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

variable {k m : ℕ} {r t ρ : ℝ} {x : Point 2} {u : Config 2 k} {y : Config 2 m}

def Beyond (r : ℝ) (y : Config 2 m) : Prop :=
  Function.Injective (withCenter y) ∧ ∀ j, 3 * r < radius (y j)

def Cluster (r : ℝ) (u : Config 2 k) : Prop :=
  Function.Injective (withCenter u) ∧ ∀ j, radius (u j) < 3 * r

theorem Beyond.wind (hρ : 0 < ρ) (hy : Exterior ρ y) : Beyond (ρ/64) y :=
  ⟨hy.1,fun j => by linarith [hy.2 j]⟩

theorem Beyond.neighborhood (hy : Beyond r y) : ∀ᶠ z in 𝓝 y, Beyond r z := by
  have he : Exterior (6*r) y := ⟨hy.1, fun j => by linarith [hy.2 j]⟩
  filter_upwards [he.neighborhood] with z hz
  exact ⟨hz.1, fun j => by linarith [hz.2 j]⟩

theorem Cluster.join (hu : Cluster r u) (hy : Beyond r y) :
    Function.Injective (withCenter (Fin.append u y)) := by
  refine centered_iff.mpr ⟨Fin.append_injective_iff.mpr
    ⟨(centered_iff.mp hu.1).1,(centered_iff.mp hy.1).1,?_⟩,?_⟩
  · intro i j h
    exact ((hu.2 i).trans (hy.2 j)).ne (congrArg radius h)
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (centered_iff.mp hu.1).2 i
    | right i =>
      rw [Fin.append_right]
      exact (centered_iff.mp hy.1).2 i

theorem unit_moving (hr : 0 < r) (hx : x ∈ unitShell) :
    radius (r • x) ∈ Set.Icc r (2*r) := by
  rw [Geometry.radius_smul hr.le]
  exact ⟨le_mul_of_one_le_right hr.le hx.1, by
    rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hx.2 hr.le⟩

theorem offset_size (ht : t ∈ Set.Ioo 0 (r/100)) (i : Index) :
    radius ((Real.sqrt 2*t) • dir i) ∈ Set.Ioo 0 (r/4) := by
  rw [Geometry.radius_smul (mul_nonneg (Real.sqrt_nonneg _) ht.1.le), radius_dir,mul_one]
  refine ⟨mul_pos (by positivity) ht.1,?_⟩
  have hh : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  linarith only [ht.1,ht.2,mul_le_mul_of_nonneg_right hh ht.1.le]

theorem displace_size (hx : radius x ∈ Set.Icc r (2*r)) {v : Point 2}
    (hv : radius v < r/4) :
    radius (x+v) ∈ Set.Ioo (3*(r/4)) (3*r) := by
  have hsub := Shell.Plane.radius_sub x (x+v)
  rw [show x - (x+v) = -v by abel, Geometry.radius_neg] at hsub
  have hadd := Shell.Plane.radius_sub (x+v) x
  rw [add_sub_cancel_left] at hadd
  exact ⟨by linarith [hx.1],by linarith [hx.1,hx.2]⟩

theorem split_window (ht : t ∈ Set.Ioo 0 (r/100)) (hx : radius x ∈ Set.Icc r (2*r))
    (hy : Beyond r y) (i : Index) :
    Beyond (r/4) (points t (x,y) i) ∧
      radius (x + (Real.sqrt 2*t) • dir i) < 3*r ∧
      radius (x - (Real.sqrt 2*t) • dir i) < 3*r := by
  let v := (Real.sqrt 2*t) • dir i
  have hr : 0 < r := by linarith [ht.1,ht.2]
  have hv : radius v ∈ Set.Ioo 0 (r/4) := offset_size ht i
  have ha := displace_size hx hv.2
  have hb : radius (x-v) ∈ Set.Ioo (3*(r/4)) (3*r) := by
    rw [sub_eq_add_neg]
    exact displace_size hx (by rw [Geometry.radius_neg]; exact hv.2)
  have he : x-v ≠ x+v := by
    intro h
    have hz : v = 0 := by
      funext j
      have h' := congrFun h j
      simp only [Pi.sub_apply,Pi.add_apply] at h'
      exact show v j = 0 by linarith
    have hp := hv.1
    simp [hz,radius] at hp
  have hm : ∀ j, 3 * (r/4) < radius (points t (x,y) i j) := by
    intro j
    cases j using Fin.cases with
    | zero => exact ha.1
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hb.1
      | succ j =>
        exact (show 3 * (r/4) < 3*r by linarith).trans (hy.2 j)
  refine ⟨⟨centered_iff.mpr ⟨?_,?_⟩,hm⟩,ha.2,hb.2⟩
  · change Function.Injective (Fin.cons (x+v) (Fin.cons (x-v) y))
    refine Fin.cons_injective_iff.mpr ⟨?_,Fin.cons_injective_iff.mpr
      ⟨?_,(centered_iff.mp hy.1).1⟩⟩
    · rintro ⟨j,hj⟩
      cases j using Fin.cases with
      | zero => exact he hj
      | succ j => exact (ha.2.trans (hy.2 j)).ne (congrArg radius hj.symm)
    · rintro ⟨j,hj⟩
      exact (hb.2.trans (hy.2 j)).ne (congrArg radius hj.symm)
  · intro j hj
    have hh := hm j
    rw [hj] at hh
    have hz : radius (0 : Point 2) = 0 := by simp [radius]
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
