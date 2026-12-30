module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Color
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Free
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
import Mathlib.Tactic.Ring

/-! The cube group and the signed permutations of the two colors act on
the lattice spins and keep the free state. This file does not use the
letters, so both the letter laws and the true potentials can import it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Recovery.Letter.Restart.Symmetry (Group3 Space Signed site site_box site_add)

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

/-- The signed permutation of the two colors. -/
def tint (s : Recovery.Letter.Restart.Symmetry.Spin) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  Stress.Color.action s.perm fun i => !s.flip i

theorem tint_apply (s : Recovery.Letter.Restart.Symmetry.Spin) (x : SpinSpace 2)
    (j : Fin (2:ℕ+)) : tint s x (s.perm j) = s.sign j*x j := by
  have hs : Stress.Color.coeff (fun i => !s.flip i) j = s.sign j := by
    cases h : s.flip j <;> simp [Stress.Color.coeff,Signed.sign,h,Stress.direction]
  have h : tint s (EuclideanSpace.single j (1:ℝ)) = s.sign j • EuclideanSpace.single (s.perm j) (1:ℝ) :=
    (Stress.Color.action_single s.perm (fun i => !s.flip i) j).trans
      (congrArg (· • EuclideanSpace.single (s.perm j) (1:ℝ)) hs)
  have h₁ : inner ℝ (tint s (EuclideanSpace.single j (1:ℝ))) (tint s x) = x j :=
    (LinearIsometryEquiv.inner_map_map _ _ _).trans
      ((EuclideanSpace.inner_single_left j (1:ℝ) x).trans (by simp))
  have h₂ : inner ℝ (tint s (EuclideanSpace.single j (1:ℝ))) (tint s x) = s.sign j*tint s x (s.perm j) :=
    (congrArg (fun v => inner ℝ v (tint s x)) h).trans ((real_inner_smul_left _ _ _).trans
      (congrArg (s.sign j*·) ((EuclideanSpace.inner_single_left (s.perm j) (1:ℝ) (tint s x)).trans
        (by simp))))
  have h₃ : s.sign j*s.sign j = 1 := (sq _).symm.trans (s.sign_sq j)
  exact ((congrArg (s.sign j*·) (h₁.symm.trans h₂)).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (·*tint s x (s.perm j)) h₃).trans (one_mul _)))).symm

/-- The site map of the cube group is a signed permutation of the axes. -/
theorem site_signed (u : Space) : ⇑(site u) =
    signedPermutation (u⁻¹).perm (fun i => if (u⁻¹).flip i then -1 else 1) := by
  funext x i
  change (if (u⁻¹).flip i then -(x ((u⁻¹).perm i)) else x ((u⁻¹).perm i)) =
    (if (u⁻¹).flip i then -1 else 1)*x ((u⁻¹).perm i)
  split_ifs <;> ring

private theorem unit (u : Space) (i : Fin 3) :
    (if (u⁻¹).flip i then -1 else 1 : ℤ) = 1 ∨ (if (u⁻¹).flip i then -1 else 1 : ℤ) = -1 := by
  split_ifs <;> simp

/-- The action on the spins. -/
def turn (a : Group3) (σ : Ω) : Ω := rotateConfig (tint a.2) (σ ∘ site a.1⁻¹)

theorem turn_law {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) (a : Group3) :
    MeasurePreserving (turn a) ν.toMeasure ν.toMeasure := by
  have h₁ : MeasurePreserving (fun σ : Ω => σ ∘ site a.1⁻¹) ν.toMeasure ν.toMeasure := by
    rw [site_signed]
    exact (NonGaussian.Threshold.reflected hν).1.cubic _ _ (unit a.1⁻¹)
  exact (⟨(rotateConfig (tint a.2)).measurable,congrArg ProbabilityMeasure.toMeasure
    (rotate_free (tint a.2) hν)⟩ : MeasurePreserving (rotateConfig (tint a.2)) ν.toMeasure ν.toMeasure).comp h₁

theorem turn_shift (a : Group3) (e : Site) (σ : Ω) :
    θ e (turn a σ) = turn a (θ (site a.1⁻¹ e) σ) := by
  funext x
  change rotatePoint (tint a.2) (σ (site a.1⁻¹ (e+x))) = rotatePoint (tint a.2) (σ (site a.1⁻¹ e+site a.1⁻¹ x))
  rw [site_add]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
