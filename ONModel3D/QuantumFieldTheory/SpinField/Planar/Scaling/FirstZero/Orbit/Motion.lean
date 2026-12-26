module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Rotation

/-! The reconstructed real moments give rigid motion invariance of
magnetic words along each tail. A repeated-window limit consequently
depends only on the separation up to orthogonal transformations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Critical.Interaction Collision NonGaussian.Harmonic Filter QFTInfra.Foundation
open Critical.Rotation (productTest_apply moment_product)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM rotationRealTestCLM_apply
    shiftProbe shiftProbe_apply)
open Return (Tail)
open Split (bump bump_at bump_concentrates concentrates_of_bumps)
open scoped Topology

variable {μ : FieldLaw 2} {Q : Matrix (Fin 3) (Fin 3) ℝ}

section Law

variable (hi : HasProducts μ) (hr : ∃ M W, Reconstructs μ M W)
include hi hr

theorem moment_euclidean (hQ : Q.transpose * Q = 1) (a : Point 2)
    (T : RealTest → RealTest) (hT : ∀ p x, T p x = p (Q.mulVec x + a)) (f g : List RealTest) :
    moment μ (f.map T) (g.map T) = moment μ f g := by
  obtain ⟨M,W,hm,hos,_⟩ := hr
  rw [← List.ofFn_get f, ← List.ofFn_get g, List.map_ofFn, List.map_ofFn,
    Word.expansion hi, Word.expansion hi]
  refine Finset.sum_congr rfl fun l _ => congrArg (_ * ·) ?_
  rw [← moment_product hm l (Fin.append (T ∘ f.get) (T ∘ g.get)),
    ← moment_product hm l (Fin.append f.get g.get)]
  apply hos.euclidean _ _ Q a hQ
  intro x
  have he : Fin.append (T ∘ f.get) (T ∘ g.get) = T ∘ Fin.append f.get g.get := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
  simp only [productTest_apply, he, Function.comp_apply, hT]

theorem moment_motion (hQ : Q.transpose * Q = 1) (a : Point 2) (f g : List RealTest) :
    moment μ (f.map fun p => shiftProbe a (rotationRealTestCLM Q hQ p))
      (g.map fun p => shiftProbe a (rotationRealTestCLM Q hQ p)) = moment μ f g := by
  refine moment_euclidean hi hr hQ (-Q.mulVec a) _ (fun p x => ?_) f g
  rw [shiftProbe_apply, rotationRealTestCLM_apply, Matrix.mulVec_sub, sub_eq_add_neg]

theorem moment_translate (a : Point 2) (f g : List RealTest) :
    moment μ (f.map (shiftProbe a)) (g.map (shiftProbe a)) = moment μ f g := by
  refine moment_euclidean hi hr (Q := 1) (by simp) (-a) _ (fun p x => ?_) f g
  rw [shiftProbe_apply, Matrix.one_mulVec, sub_eq_add_neg]

end Law

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {Δ : ℝ} {U : Tail}

section
variable (h : Snapshot ν S z μ U)
include h

theorem Snapshot.moment_motion (hQ : Q.transpose * Q = 1) (a : Point 2) (f g : List RealTest) :
    moment μ (f.map fun p => shiftProbe a (rotationRealTestCLM Q hQ p))
      (g.map fun p => shiftProbe a (rotationRealTestCLM Q hQ p)) = moment μ f g :=
  Orbit.moment_motion h.regular.products h.reconstructs hQ a f g

theorem Snapshot.moment_translate (a : Point 2) (f g : List RealTest) :
    moment μ (f.map (shiftProbe a)) (g.map (shiftProbe a)) = moment μ f g :=
  Orbit.moment_translate h.regular.products h.reconstructs a f g

theorem Snapshot.rigid {k : ℕ} {x y : Point 2} {c d : ℝ} (hQ : Q.transpose * Q = 1)
    (hc : RepeatLimit μ k x y c) (hd : RepeatLimit μ k (Q.mulVec (x-y)) 0 d) : c = d := by
  let move (f : RealTest) := shiftProbe y (rotationRealTestCLM Q hQ f)
  let C := ‖(rotationPointEquiv Q hQ).symm.toContinuousLinearMap‖
  have hr : Tendsto (fun j => C * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using Rotation.radius_tendsto.const_mul C
  have hf (w : Point 2) :
      Concentrates (fun j => move (bump (Q.mulVec (w-y)) j)) w := by
    refine concentrates_of_bumps hr fun j => ?_
    simpa only [sub_add_cancel] using
      (Magnetic.rotated hQ (bump_at (Q.mulVec (w-y)) j)).shift y
  have hg : Concentrates (fun j => move (bump 0 j)) y := by
    simpa only [sub_self, Matrix.mulVec_zero] using hf y
  refine tendsto_nhds_unique_of_eventuallyEq (hc _ _ (hf x) hg)
    (hd _ _ (bump_concentrates _) (bump_concentrates _)) (Eventually.of_forall fun j => ?_)
  simpa only [List.map_replicate, repeated, move] using congrArg Complex.re
    (h.moment_motion hQ y (List.replicate k (bump (Q.mulVec (x-y)) j))
      (List.replicate k (bump 0 j)))

end

variable (h : Sample ν S z μ Δ U)
include h

theorem Sample.moment_motion (hQ : Q.transpose * Q = 1) (a : Point 2) (f g : List RealTest) :
    moment μ (f.map fun p => shiftProbe a (rotationRealTestCLM Q hQ p))
      (g.map fun p => shiftProbe a (rotationRealTestCLM Q hQ p)) = moment μ f g :=
  h.snapshot.moment_motion hQ a f g

theorem Sample.moment_translate (a : Point 2) (f g : List RealTest) :
    moment μ (f.map (shiftProbe a)) (g.map (shiftProbe a)) = moment μ f g :=
  h.snapshot.moment_translate a f g

theorem Sample.rigid {k : ℕ} {x y : Point 2} {c d : ℝ} (hQ : Q.transpose * Q = 1)
    (hc : RepeatLimit μ k x y c) (hd : RepeatLimit μ k (Q.mulVec (x-y)) 0 d) : c = d :=
  h.snapshot.rigid hQ hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
