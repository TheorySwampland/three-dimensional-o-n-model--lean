module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Geometry.Zone
import Mathlib.Tactic.FinCases

/-! Screen readings on either side of a moving plane become
lower-slab readings after moving the plane to zero and reflecting
the upper side. The rounding cost is absorbed in a smaller gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure Window)
open Wall.Separation.Patch (Reading Valid normalizedLaw)
open Stiffness.Markov (mirror reindex)
open Boundary (centered)
open Forward.Region (zone normal)
open Collar (table)
open Recovery (location)
open scoped Topology InnerProductSpace

local notation "Spin" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t w s a c δ : ℝ}
    {ι : Type*} {l : Filter ι} {U : Ultrafilter ι} {j : ι → ℕ}
    {X Y Z : ι → Reading} {M : ι → Pair}

open PhaseDiagram.Pressure (box_mem_iff)
open Forward.Region (normal)

def folded (up : Bool) (m : ℕ) (W : Reading) : Reading :=
  if up then centered m W ∘ reindex (mirror 2 0) else centered m W

theorem folded_bound {W : Reading} (hv : Valid W) (up : Bool) (m : ℕ) :
    Stress.Fixed.Gap.Report.Test (folded up m W) 1 := by
  have hh : Measurable (centered m W) := hv.1.comp (continuous_shift _).measurable
  cases up
  · exact ⟨hh,fun _ => hv.abs _⟩
  exact ⟨hh.comp (reindex _).continuous.measurable,fun _ => hv.abs _⟩

private theorem centered_small {r m : ℕ} {x : Site}
    (hx : x ∈ localBoxAt (m:ℤ) r) :
    (Pi.single 2 (-(m:ℤ)):Site) + x ∈ box r := by
  refine (box_mem_iff _ _).mpr fun i => ?_
  have ht := abs_le.mp (Stiffness.Geometry.mem_move_box.mp hx i)
  rw [Pi.add_apply,Pi.single_neg,Pi.neg_apply,neg_add_eq_sub]
  exact ht

private theorem mirror_box {r : ℕ} {x : Site} (hx : x ∈ box r) :
    mirror 2 0 x ∈ box r := by
  refine (box_mem_iff _ _).mpr fun i => ?_
  have hi := (box_mem_iff _ _).mp hx i
  by_cases h : i = 2
  · subst i
    rw [Stiffness.Markov.mirror_apply]
    omega
  simpa [Stiffness.Markov.mirror,QFTInfra.LatticeMaximalCorrelation.axisReflection,h] using hi

theorem panels (h : Realizes ν S p u Q) (hj : Tendsto j l atTop)
    (ht : 0 < t) (hw : 0 < w) (hc : 0 < c) (ha : c < a) (up : Bool)
    (hx : ∀ i, Valid (X i))
    (hs : ∀ᶠ i in l, DependsOn (X i) (table h (Forward.Region.zone t w a up) (j i))) :
    Heat.Panel l (u ∘ j) c (3*w) (fun i => folded up (level t u (j i)) (X i)) := by
  have he := (level_limit h ht).dist (tendsto_const_nhds (x := t))
  rw [dist_self] at he
  have hb := ((size_limit h (by positivity : 0 ≤ 3*w)).sub he).eventually_const_lt
    (by linarith : 5*w/2 < 3*w-0)
  have hd := ((size_limit h hc.le).add he).eventually_lt_const (by rwa [add_zero] : c+0 < a)
  filter_upwards [hj.eventually hb,hj.eventually hd,hs] with i hi hj' hs'
  let n := j i
  let m := level t u n
  let A := Window.mesh h n
  let q := ⌊c*u n⌋₊
  let r := ⌊3*w*u n⌋₊
  have small (x : Site) (hx : x ∈ table h (Forward.Region.zone t w a up) n) :
      (Pi.single 2 (-(m:ℤ)):Site) + x ∈ box r := by
    apply centered_small
    apply (local_iff A).mpr
    rw [Int.cast_natCast]
    refine (dist_triangle _ (center t) _).trans ?_
    rw [center_distance,dist_comm t]
    exact (add_le_add hx.2.1.le le_rfl).trans (le_sub_iff_add_le.mp hi.le)
  have gap (x : Site) (hx : x ∈ table h (Forward.Region.zone t w a up) n) :
      if up then (m:ℤ) + q ≤ x 2 else x 2 ≤ (m:ℤ) - q := by
    have hh : A.val * q + dist (A.val * m) t < a := hj'
    have h₁ := hx.2.2
    change a < (if up then A.val * (x 2:ℝ) - t else t - A.val * (x 2:ℝ)) at h₁
    rw [Real.dist_eq] at hh
    split_ifs at h₁ ⊢
    · have hb : A.val * ((m:ℝ) + q) < A.val * (x 2:ℝ) := by
        rw [mul_add]
        linarith only [hh,h₁,le_abs_self (A.val*(m:ℝ)-t)]
      exact_mod_cast (lt_of_mul_lt_mul_left hb A.property.le).le
    have hb : A.val * (x 2:ℝ) < A.val * ((m:ℝ) - q) := by
      rw [mul_sub]
      linarith only [hh,h₁,neg_le_abs (A.val*(m:ℝ)-t)]
    exact_mod_cast (lt_of_mul_lt_mul_left hb A.property.le).le
  refine ⟨folded_bound (hx i) _ _,?_,?_⟩
  · intro σ τ hστ
    cases up
    · refine hs' fun x hx => hστ ((Pi.single 2 (-(m:ℤ)):Site)+x) ?_
      have hz : x 2 ≤ (m:ℤ) - q := gap x hx
      change ((Pi.single 2 (-(m:ℤ)):Site)+x) 2 ≤ -(q:ℤ)
      rw [Pi.add_apply,Pi.single_eq_same]
      omega
    refine hs' fun x hx => hστ (mirror 2 0 ((Pi.single 2 (-(m:ℤ)):Site)+x)) ?_
    have hz : (m:ℤ) + q ≤ x 2 := gap x hx
    change mirror 2 0 ((Pi.single 2 (-(m:ℤ)):Site)+x) 2 ≤ -(q:ℤ)
    rw [Stiffness.Markov.mirror_apply,Pi.add_apply,Pi.single_eq_same]
    omega
  intro σ τ hστ
  cases up
  · exact hs' fun x hx => hστ _ (small x hx)
  exact hs' fun x hx => hστ _ (mirror_box (small x hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
