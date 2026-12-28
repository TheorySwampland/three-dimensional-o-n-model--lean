module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Limit
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Translate across the two unit spheres. Both orientations
of the translated small pulse are exterior tests, including
when the first one is read through the adjoint isometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B : ℝ} {v w : Magnetic Q} {F : Test}


def moved (i : Site) : Field 2 →L[ℝ] Field 2 := (Selection.Reference.translate i).precomp ℝ

def shift (i : Site) (F : Test) : Test := F.compContinuous ⟨_,(moved i).continuous⟩

def back (F : Test) := shift (-(endSite 1)) F

theorem inverse (F : Test) : across (back F) = F := by
  ext ω
  change F (moved (-(endSite 1)) (fieldShift ω)) = F ω
  apply congrArg F
  apply ContinuousLinearMap.ext
  intro g
  change ω (Selection.Reference.translate (endSite 1) (Selection.Reference.translate (-(endSite 1)) g)) = ω g
  apply congrArg ω
  rw [← ContinuousLinearMap.comp_apply,← Selection.Reference.translate_add,add_neg_cancel]
  apply SchwartzMap.ext
  intro x
  simp [Selection.Reference.translate,SchwartzMap.compSubConstCLM_apply]
  change g (x-0) = g x
  rw [sub_zero]

theorem away (ha : a ≤ 1) (hF : Annular a F) {i : Site} (hi : |(i 1 : ℝ)| = 1) :
    Outside (1/4) (shift i F) := by
  intro ω η he
  refine hF (moved i ω) (moved i η) fun g hg => he (Selection.Reference.translate i g) ?_
  intro x hx
  let z : Point 2 := fun j => (i j : ℝ)
  change g (x-z) = 0
  apply hg
  intro h₀
  have hz : 1 ≤ ‖z‖ := by
    have hh := norm_le_pi_norm z 1
    rwa [Real.norm_eq_abs,show z 1 = (i 1 : ℝ) from rfl,hi] at hh
  have h := norm_le_norm_sub_add z x
  rw [norm_sub_rev] at h
  linarith only [h,hz,(Collision.norm_le_radius x).trans hx,
    (Collision.norm_le_radius (x-z)).trans_lt h₀.2,ha]

variable (hi : Invariant Q)

theorem adjoint_probe (F : Test) :
    (motion hi).toContinuousLinearMap.adjoint (probe Q F) = probe Q (back F) := by
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪motion hi y,probe Q F⟫_ℝ = _
  rw [← (motion hi).inner_map_map y (probe Q (back F)),motion_probe,inverse]

theorem adjoint_mem (ha : a ≤ 1) (hF : Annular a F) :
    (motion hi).toContinuousLinearMap.adjoint (probe Q F) ∈ space Q (1/4) := by
  rw [adjoint_probe]
  exact mem (away ha hF (i := -(endSite 1)) (by simp [endSite]))

theorem motion_mem (hv : Germ 1 v) : motion hi v ∈ space Q (1/4) := by
  rw [← SetLike.mem_coe,← (closed Q (1/4)).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨G,hG,hh⟩ := hv.approx hδ
  have hg : Outside (1/4) (across G) := away le_rfl hG (i := endSite 1) (by simp [endSite])
  refine ⟨_,mem hg,?_⟩
  rw [← motion_probe hi,dist_eq_norm,← map_sub,LinearIsometry.norm_map]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
