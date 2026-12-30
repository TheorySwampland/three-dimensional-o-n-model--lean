module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Placement
import Mathlib.Tactic.FinCases

/-! On the top face of the box, any multiplier with zero weak
field projection vanishes between arbitrary strong plane vectors.
These vectors are written in the centered wall coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary

open Filter MeasureTheory Critical Uniqueness StatisticalMechanics
open NonGaussian (betaChi)
open Wall (vacuum)
open Wall.Separation (Window)
open Wall.Separation.Patch (Reading WeakZero)
open Recovery.Plane.Transport (embed embedded)
open Collar (Sample)
open scoped Topology InnerProductSpace BoundedContinuousFunction

local notation "Spin" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Spin} {G : Ξ → Field 2} {l : Filter ι} {j : ι → ℕ}
    {V : ι → Lp ℝ 2 ρ} {Z : ι → Reading} {b : ℕ → ℕ} {c : ℝ}

open Detection.Positive (square size)
open Detection.Positive.Cross (Frame Space)
open Selection.Threshold (Fiber)
open Thermal.Dose.Transport.Physical.Sample (Strong)
open PhaseDiagram.Pressure (box_mem_iff)
open Turn (level face outsideRadius)

variable {t w s : ℝ}

private theorem coord_le {i : ℕ} {x : Site} {k : Fin 3} (hw : 0 < w)
    (hx : |Recovery.location (Window.mesh h i) x k| < w) :
    |x k| ≤ (size w (u i) : ℤ) := by
  have hi : 0 < (u i:ℝ) := by exact_mod_cast h.pos i
  change |(u i:ℝ)⁻¹ * (x k:ℝ)| < w at hx
  rw [abs_mul,abs_of_pos (inv_pos.mpr hi),← div_eq_inv_mul] at hx
  have hh : |(x k:ℝ)| ≤ (size w (u i) : ℝ) :=
    ((div_lt_iff₀ hi).mp hx).le.trans
      ((mul_le_mul_of_nonneg_right (show w ≤ 2*w by linarith) hi.le).trans (Nat.le_ceil _))
  exact_mod_cast hh

theorem centered_depends {i : ℕ} {Z : Reading} (hw : 0 < outsideRadius w s)
    (hz : DependsOn Z (face h t w s i)) :
    DependsOn (centered (level t u i) Z) (square (size (outsideRadius w s) (u i)) : Set Site) := by
  intro σ τ he
  refine hz fun x hx => he ((Pi.single 2 (-(level t u i:ℤ)):Site)+x) ?_
  obtain ⟨hx,h₁,h₂⟩ := Turn.mem_face.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨(box_mem_iff _ _).mpr fun k => ?_,by simp [hx]⟩
  fin_cases k
  · simpa using abs_le.mp (coord_le hw h₁)
  · simpa using abs_le.mp (coord_le hw h₂)
  simp [hx]

variable {P : Fiber} {C : Frame P l} {X Y : ι → Space} {x y : P.E}

theorem Magnetic.face [CompleteSpace P.E] {r : Sample h ρ π G} {hν : IsFreeBoundaryState betaChi ν}
    (hd : Magnetic r hν j C) (ha : Access C (u ∘ j)) (hS : IsRawField S)
    (ht : 0 < t) (hw : 0 < outsideRadius w s)
    (hj : Tendsto j l atTop) (hm : ∀ i, Measurable (Z i)) (hb : ∀ i σ, |Z i σ| ≤ 1)
    (hs : ∀ᶠ i in l, DependsOn (Z i) (face h t w s (j i))) (hz : WeakZero h l j Z)
    (hx : Strong C X x) (hy : Strong C Y y) :
    Tendsto (fun i => form (centered (level t u (j i)) (Z i)) (X i) (Y i)) l (𝓝 0) := by
  let F := fun i => centered (level t u (j i)) (Z i)
  have hf (i) : Measurable (F i) := (hm i).comp (continuous_shift _).measurable
  have hb' (i σ) : |F i σ| ≤ 1 := hb _ _
  choose W hW hw' using fun i => Wall.Separation.Patch.Density.angular
    (W := F i) ⟨hf i,hb' i⟩
  refine ha.test hw hf hb' (hs.mono fun i hi => centered_depends hw hi)
    (fun i => ⟨hW i,hw' i⟩) ?_ hx hy
  exact fun _ hu => hd.zero hS (Turn.level_limit h ht) hj hm hz
    (fun i => ⟨hW i,hw' i⟩) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary
end
