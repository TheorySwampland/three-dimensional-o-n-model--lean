module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Reads
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Invariant

/-! The exterior source is the translated transpose of the same
kernel as the interior one. Viewed from an earlier plane it has
exactly the same forecast as the forward kernel at the opposite
distance. The coordinate average preserves the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State)
open Transfer (plane)
open Positive.Opposite (reverse)
open Stiffness.Markov (upper lower reindex mirror)
open Mixing (average averaged wave_average wave_smul)
open Positive.Cross (wave Space Frame)
open Selection.Threshold (Fiber)
open Cone (Realizes)

variable {h p q : ℕ} {X Y : Observable} {c : ℝ}

theorem read_above (K : Kernel ↥(square h)) :
    DependsOn (read h K) (Stiffness.Markov.upper 2 0) := by
  have ht := Lift.reverse_upper (Opposite.before K)
  rwa [reverse_twice] at ht

private theorem recenter_integral (p : ℤ) (X Y : Observable) :
    (∫ σ, atTime p X σ * Y σ ∂vacuum) = ∫ σ, X σ * atTime (-p) Y σ ∂vacuum := by
  have h := shifted_integral (Pi.single 2 p) (X * atTime (-p) Y)
  change (∫ σ, atTime p X σ * atTime p (atTime (-p) Y) σ ∂vacuum) = _ at h
  rw [time_add,add_neg_cancel,time_zero] at h
  exact h

private theorem plane_inner {F : Observable} (hF : DependsOn F (plane 0)) (X : Observable) :
    ⟪project0 X,project0 F⟫_ℝ = ∫ σ, X σ * F σ ∂vacuum := by
  rw [real_inner_comm,Disk.test,project_test X F hF]
  exact integral_congr_ae (.of_forall fun _ => mul_comm ..)

theorem earlier_projection (hp : 0 < p) (hh : 1 ≤ h) (K : Kernel ↥(square h)) :
    project0 (atTime p (read h (transpose K))) = project0 (atTime (-(p:ℤ)) (read h K)) := by
  rw [← project_reverse (atTime (-(p:ℤ)) _),mirror_time,neg_neg,← sub_eq_zero]
  refine Disk.detect _ 1 (fun _ => zero_lt_one) fun F hF => ?_
  rw [one_mul,inner_sub_left,plane_inner hF,plane_inner hF,
    recenter_integral,recenter_integral,sub_eq_zero]
  have hd : DependsOn (atTime (-(p:ℤ)) F) (square h : Set Site)ᶜ := by
    intro σ τ he
    apply hF
    intro z hz
    refine he (Pi.single 2 (-(p:ℤ)) + z) ?_
    intro hx
    have ht : (Pi.single 2 (-(p:ℤ)) + z : Site) 2 = 0 := (Finset.mem_filter.mp hx).2
    rw [Pi.add_apply,Pi.single_eq_same] at ht
    change z 2 = 0 at hz
    omega
  let A := atTime (-(p:ℤ)) F
  rw [Wall.pull (read h (transpose K)) A.continuous.measurable hd (Wall.integrable A),
    Wall.pull (reverse (read h K)) A.continuous.measurable hd (Wall.integrable A),
    Opposite.predict_transpose hh]
  rfl

theorem embed_forecast (p : ℕ) (X : Observable) :
    Cross.Plane.embed (forecast p X) = wave p X := by
  rw [← Mixing.Purify.read_eq,Mixing.Purify.read,recenter_time]
  rfl

theorem translate_wave (hh : 1 ≤ h) (hp : q < p) (K : Kernel ↥(square h)) :
    wave q (atTime p (read h (transpose K))) = wave (p-q) (read h K) := by
  rw [← embed_forecast,← embed_forecast,forecast,forecast,time_add,
    show -(q:ℤ)+p = ((p-q:ℕ):ℤ) by omega,earlier_projection (by omega) hh]

theorem translate_average (hh : 1 ≤ h) (hp : q < p) (K : Kernel ↥(square h)) :
    wave q (average (atTime p (read h (transpose K)))) =
      wave (p-q) (average (read h K)) := by
  rw [wave_average,wave_average,translate_wave hh hp]

theorem scale_average (p : ℕ) (c : ℝ) (X : Observable) :
    wave p (average (c • X)) = c • wave p (average X) := by
  rw [wave_average,wave_average,wave_smul]
  simp only [map_smul,← smul_add]
  rw [smul_comm]

theorem forecast_smul (c : ℝ) (p : ℤ) (X : Observable) :
    forecast p (c • X) = c • forecast p X :=
  map_smul project0 c (atTime (-p) X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
