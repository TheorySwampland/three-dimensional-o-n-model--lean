module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Magnetic

/-! # A unit cubic representative on an arbitrary matched schedule -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C p : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {c : Part} {Y Z : Local c n}

open Shell.Visitor (Schedule Uniform physical)

theorem test_polarization (c : Part) : Shell.Visitor.UnitTest (polarization c) := by
  refine ⟨polarization_symm c,fun i j => ?_⟩
  cases c <;> fin_cases i <;> fin_cases j <;> norm_num [polarization]

theorem admissible_physical (Δ B : ℝ) (z : Spacing → Spacing) (a : Spacing) (R : ℕ+)
    (c : Part) : Admissible c (physical Δ B z a R (polarization c)) := by
  let r := Shell.Visitor.ratio Δ z a R
  have h := (admissible_template Δ B z R c).smul (-(a.val⁻¹)^3)
  rw [Shell.Visitor.physical_eq] at h
  have hr : r ≠ 0 := (Shell.Visitor.ratio_pos ..).ne'
  have he := h.smul r⁻¹
  rwa [inv_smul_smul₀ hr] at he

theorem physical_presents (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hu : Uniform ν z K Δ B (mesh ∘ n) R)
    (he : Y.X = fun j => physical Δ B z (mesh (n j)) (R j) (polarization c)) :
    Y.Presents ν z (magneticProbe K Δ B) 1 := by
  refine Local.presents_of_continuous
    (fun {_} l {_} hy => magneticProbe_continuousAt hν hS h B c l hy) ?_
  intro φ hφ m l y hy x hx
  have position_zero (a : Spacing) : position a 0 = 0 := by funext i; simp [position]
  have hl : Tendsto (fun j => Shell.Visitor.locate ((mesh ∘ n) (φ j)) (0,x j))
      atTop (𝓝 (0,y)) := by
    simpa only [Shell.Visitor.locate,Function.comp_apply,position_zero] using!
      (tendsto_const_nhds (x := (0:Point 2))).prodMk_nhds hx
  rw [one_mul,magneticProbe_target,he]
  exact hu.moving hν hS h l hφ hl hy
    (A := fun _ => polarization c) (fun _ _ => tendsto_const_nhds)

theorem representative (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hs : Schedule Δ B z (mesh ∘ n) R C) (hu : Uniform ν z K Δ B (mesh ∘ n) R) (c : Part) :
    ∃ Y : Local c n, Y.X = (PointSource.stress hn hs (polarization c)).X ∧
      Y.Degree 3 ∧ Y.Presents ν z (magneticProbe K Δ B) 1 := by
  let U := PointSource.stress hn hs (polarization c)
  let Y : Local c n := ⟨U.X,U.r,fun _ => admissible_physical ..,U.support,U.shrinks⟩
  refine ⟨Y,rfl,⟨2*C,mul_pos zero_lt_two hs.positive,?_⟩,physical_presents hν hS h hu rfl⟩
  exact PointSource.stress_power hn hs (test_polarization c) 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
