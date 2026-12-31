module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A source supported behind the plane of the cut has no
readings up to angle π/2. The remaining quadrature can therefore
be folded using the same angle for every mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open Critical Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Recovery.Plane (space project mirror_preserving vacuum future)
open Critical.Rotation (Plane)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {ψ : Plane → ℝ} {c σ Δ s : ℝ} {X Y : Lp ℝ 2 Q.toMeasure} {N : ℕ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

open UniqueCFT.Modular (Cyclic standard)
open Fan (rotated total cap)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H} {Ω : H} {l : ℝ}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω} {U : Fin N → Lp ℝ 2 Q.toMeasure}

open Stack
open QFTInfra.Foundation (Point)

variable {A : ℝ} {F : Point 2 → ℝ} {n : ℕ}

def Outside (F : Point 2 → ℝ) : Prop := ∀ x ∈ future, 0 ≤ x 2 → F x = 0

theorem zero_ray (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (u : Upper (3-Δ) A F) (ho : Outside F) {Y : ℝ → Lp ℝ 2 Q.toMeasure}
    (hY : ∀ θ, RayReading hm c (leaf n (u.cut n) θ) (Y θ))
    (θ : ℝ) (hθ : θ ∈ Icc 0 π) (hle : θ ≤ 2*π/4) : Y θ = 0 := by
  refine (hY θ).zero hu fun p => ?_
  by_contra hp
  have hw := (u.window n).gap
  have ht := leaf_support hw hθ hp
  have hp' : 0 < p 1 := pos_of_mul_pos_right (one_pos.trans_le ht) n.cast_nonneg
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc
    ⟨by linarith only [hθ.1,pi_pos],by linarith only [hle]⟩
  have hh := right_ne_zero_of_mul hp
  have h₀ : leafPoint θ p ∈ future :=
    pos_of_mul_pos_right (one_pos.trans_le (hw _ hh)) n.cast_nonneg
  have he := ho _ h₀ (by rw [leafPoint_two]; exact mul_nonneg hc hp'.le)
  exact hh (by rw [Upper.cut_apply,he,zero_mul])

theorem window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hact : Fan.Acts M j hm c) (u : Upper (3-Δ) A F) (hA : 0 < A)
    (ho : Outside F) (hv : DensityReads hu (future.indicator F) X) :
    Approx M j (tilt_preserving hν hS hp hQ) (A*prepareScale Δ) X := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hc := hv.limit ⟨hΔ.1,by linarith only [hΔ.2]⟩ u.exhaust
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp hc _ (half_pos hε)).exists
  have hw := u.window n
  obtain ⟨Y,hY⟩ := hw.rays hν hS hp hQ hm c
  have hb := u.exhaust.le n
  have hq := hw.quad_ray hu hν hS hp hQ hΔ hA hb hY
  obtain ⟨N,hN,hN'⟩ := ((eventually_gt_atTop 0).and
    (Metric.tendsto_nhds.mp hq _ (half_pos hε))).exists
  let ht := tilt_preserving hν hS hp hQ
  refine ⟨total (rotated ht (2*π) (fun i : Fin N => Y (node N i))),
    ⟨N,fun i => Y (node N i),hN,fun i => fixed_ray hν hS hQ hn (hY _),fun i => ?_,
      fun i => ?_,rfl⟩,?_⟩
  · exact hact (hY _) (hw.flatTest_inside _ (node_mem hN i.isLt.le))
  · refine RayReading.tame hu hg hΔ (hY _) hA.le (leaf_nonneg hw.window.2 _ _)
      (leaf_le hw.window.2 hb _ _) (mul_pos hA (prepareScale_pos _)) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (size_lt_prepareScale Δ).le (sq_nonneg A)
  rw [← Fan.quad_eq_total _ hN (zero_ray hu u ho hY),dist_comm]
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add hN' hn')).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
