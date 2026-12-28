module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Report

/-! Physical root positions in a finite sensor table. One inverse
mesh factor accompanies every translation derivative and the rotation
coordinates are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian MeasureTheory QFTInfra.Foundation Stress.Fixed.Construction
open Mesh
open Stress.Fixed.Construction.Response

variable {I : Type} {T : Grid.Table I} {h M : ℝ} {n : ℕ} {i : Fin n → I}
    {e : Point 2}

def motion (A : Potential) := Response.Flux.rigid (Response.Flux.field (velocity A))

def exactWeight (A : Potential) (T : Grid.Table I) (h : ℝ) (o e : Point 2) :
    Response.Root.Weight I :=
  fun n i b => h⁻¹ ^ Chain.steps b * coefficient A n (Response.Root.points T h o e n i) b

theorem split (A : Potential) (ht : T.pos T.root = 0) (hh : 0 < h) (hM : 1 ≤ M)
    (he : ‖e‖ ≤ h) (hs : 2 * (h*M) ≤ 1/4) (o : Point 2) (hi : Grid.Included T M n i)
    (b : Fin n → Posterior.Axis) :
    exactWeight A T h o e n i b = Response.Root.affine (Stress.strain (velocity A) o) T n i b +
      Response.Root.correction (Flux.quadratic (Flux.field (velocity A)) o) T h o e n i b +
      Response.Root.correction (Flux.remainder (Flux.field (velocity A)) o) T h o e n i b := by
  rw [exactWeight,coefficient_split A o
    (Flux.close hs (Response.Root.points_bound ht hh hM he o hi)),
    mul_add,mul_add,Response.Root.affine_conversion _ hh]
  rfl

variable [Fintype I] {ν : Grid.Law}

theorem rooted_place (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (Y : I × Fin 2 → ℝ) (A : Potential) (n : ℕ) :
    Chain.rooted (Response.Root.place T a h o e) ν Y (h*M) (motion A) (boundary A) n =
      Response.Root.chain ν M (exactWeight A T h o e) T Y n := by
  classical
  unfold Chain.rooted Response.Root.chain
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : Grid.Included T M n i
  · rw [ite_eq_left ((Response.Root.included_place T a hh M o e n i).mpr hi),ite_eq_left hi]
    unfold Chain.atTuple
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Response.Root.mixed_place hν T a h o e Y n i b]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  rw [ite_eq_right (mt (Response.Root.included_place T a hh M o e n i).mp hi),ite_eq_right hi]

open Mesh.Chain.Detector (joint)

def report (ν : Grid.Law) (T : Grid.Table I) (A : Potential) (w : ℝ)
    (p : Probe.Sample I) : ℝ :=
  let Y := Posterior.output T.signal p
  Chain.rooted T ν Y w (motion A) (boundary A) 2 +
    Chain.rooted T ν Y w (motion A) (boundary A) 3

theorem report_place (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (A : Potential) (p : Probe.Sample I) :
    report ν (Response.Root.place T a h o e) A (h*M) p =
      Response.Root.strain ν M (exactWeight A T h o e) T (Grid.report T (Posterior.shift a p.1) p.2) := by
  let Y := Grid.report T (Posterior.shift a p.1) p.2
  exact congrArg₂ (· + ·) (rooted_place hν T a hh M o e Y A 2)
    (rooted_place hν T a hh M o e Y A 3)

theorem mean_place (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (A : Potential) (σ : SpinConfiguration 2) :
    Probe.mean (report ν (Response.Root.place T a h o e) A (h*M)) σ =
      Response.Root.root ν M (exactWeight A T h o e) T (Posterior.shift a σ) :=
  integral_congr_ae (.of_forall fun ξ => report_place hν T a hh M o e A (σ,ξ))

theorem centered_place (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (A : Potential) (σ : SpinConfiguration 2) :
    Grid.centered ν (Probe.mean (report ν (Response.Root.place T a h o e) A (h*M))) σ =
    Grid.centered ν (Response.Root.root ν M (exactWeight A T h o e) T) (Posterior.shift a σ) := by
  simp only [Grid.centered, mean_place hν T a hh]
  exact congrArg (_ - ·) ((Posterior.shift_preserving hν a).integral_comp' _)

theorem report_two (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (A : Potential)
    (hi : MemLp (fun p : Probe.Sample I => Response.Root.strain ν M (exactWeight A T h o e) T
      (Grid.report T p.1 p.2)) 2 (joint ν I).toMeasure) :
    MemLp (report ν (Response.Root.place T a h o e) A (h*M)) 2 (joint ν I).toMeasure := by
  have hp : MeasurePreserving (Prod.map (Posterior.shift a) id)
      (joint ν I).toMeasure (joint ν I).toMeasure :=
    (Posterior.shift_preserving hν a).prod (MeasurePreserving.id _)
  exact (hi.comp_measurePreserving hp).ae_eq
    (.of_forall fun p => (report_place hν T a hh M o e A p).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
end
