module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Outer.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Channel.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Passage

/-! Translate the physical ball to the origin. A vanishing
probability in its exterior remains vanishing after normalizing
any insertion with the first prediction bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Critical Uniqueness
open QFTInfra.Foundation
open Recovery (location)
open Wall.Separation (Window)
open Collar (table)
open Metric (ball)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed (IsBoundedObservable prediction prediction_smul)
open Equator.Rigid (Measured)
open Selection.Network.Eliminate (sampleMesh radius_limit)
open Selection.Network.Eliminate.Origin (Middle Signed)
open Selection.Network.Eliminate.Origin.Cap
open Boundary (centered)
open Density (Paid)
open Delete.Exterior (Motion)
open scoped Classical Topology

namespace Outer

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s r δ : ℝ}
    {d b C : ℝ} {n N : ℕ → ℕ}
variable {ι : Type*} {l : Filter ι} {j : ι → ℕ} {M : ι → Pair} {a : ℝ}

theorem shifted {q v : ℕ} {Y : Reading} {D : Set Site}
    (hy : DependsOn Y Dᶜ) (hq : (localBoxAt v q : Set Site) ⊆ D) :
    DependsOn (centered v Y) (box q : Set Site)ᶜ := by
  intro σ τ he
  refine hy fun x hx => he ((Pi.single 2 (-(v:ℤ)) : Site) + x) ?_
  intro hi
  apply hx
  apply hq
  rw [Pi.single_neg,neg_add_eq_sub] at hi
  exact Stiffness.Geometry.mem_move_box.mpr fun i => by
    simpa only [Pi.sub_apply] using
      (abs_le.mpr ((Pressure.box_mem_iff _ _).mp hi i))

theorem dominates (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 ≤ C) (hj : Tendsto j l atTop) (ht : 0 < t) (ha : a < d)
    (hN : Tendsto (fun i => (Wall.Separation.Window.mesh h i).val * (N i:ℝ)) atTop (𝓝 a))
    (hr : ∀ᶠ i in atTop, n i < N i) (hf : Priced ν n N C)
    (hm : ∃ c > (0:ℝ), Tendsto (fun i => ((fieldMeasure (M i)).mass:ℝ)) l (𝓝 c))
    (hx : Paid l (n ∘ j) (fun i => centered (level t u (j i)) (M i).source)) :
    Dominates l (fun i => (table h (ball (center t) d) (j i))ᶜ)
      (fun _ => vacuum) (fun i => (normalizedLaw (fieldMeasure (M i))).toMeasure) := by
  obtain ⟨c,hc,hm⟩ := hm
  obtain ⟨B,hB,hp⟩ := hx
  apply Dominates.of_limits hj
  intro U hu Y hy hs hz
  let Z i := centered (level t u (j i)) (Y i)
  have hZ (i) : Valid (Z i) :=
    ⟨(hy i).1.comp (continuous_shift _).measurable,fun _ => (hy i).2 _⟩
  have h₀ : Tendsto (fun i => ∫ σ, centered (level t u (j i)) (M i).source σ * Z i σ ∂vacuum)
      (U : Filter ι) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hl := hz.sqrt.const_mul (C*B)
    rw [Real.sqrt_zero,mul_zero] at hl
    have h₁ := uniform hν hC hr hf hB.le (half_pos hε)
    filter_upwards [hp.filter_mono hu,(hj.mono_left hu).eventually h₁,
      (hj.mono_left hu).eventually (box_small h ht hN ha),
      hl.eventually_lt_const (half_pos hε)] with i hi he hb he'
    have heq : (∫ σ, Z i σ ∂vacuum) = ∫ σ, Y i σ ∂vacuum :=
      shift_integral (-(level t u (j i):ℤ)) (Y i)
    have ha' := he _ hi.1 hi.2.1 hi.2.2 _ (hZ i) (shifted (hs i) hb)
    rw [heq] at ha'
    rw [Real.dist_eq,sub_zero]
    exact ha'.trans_lt ((add_lt_add_left he' _).trans_eq (add_halves ε))
  have he := ((hm.mono_left hu).inv₀ hc.ne').mul h₀
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [(hm.mono_left hu).eventually_const_lt hc] with i hi
  exact (centered_source hi (level t u (j i)) (Y i)).symm

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
