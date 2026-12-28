module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Unpack

/-!
# The ordinary charged word against a fixed reference point

A unit point gives single-charge value one. The comparison determinant
therefore identifies the three-charge coefficient with the charged
four-point reading, independently of the exterior.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt tripleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open scoped Topology


def anchor : Point 2 := Pi.single 0 1

theorem anchor_ne : anchor ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  simp [anchor] at h₀

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
    {P N : List (Point 2)} {u v : Point 2}

theorem anchor_pair (hc : Channel ν z K Δ c) : reading K c [0] [anchor] = 1 := by
  rw [hc.pair anchor_ne.symm]
  norm_num [powerKernel, Critical.Interaction.radius, anchor, Fin.sum_univ_three, Pi.single_apply]

def reference (G : Words) (u v : Point 2) (s : ℝ) : ℝ :=
  G [0, s • u] [s • v, anchor]

def residual (G : Words) (Δ : ℝ) (u v : Point 2) (s : ℝ) (P N : List (Point 2)) : ℝ :=
  s ^ (2 * Δ) * (G (0 :: s • u :: P) (s • v :: N) - reference G u v s * G (0 :: P) N)

theorem aggregate_residual (G : Words) (Δ : ℝ) (u v : Point 2) (s : ℝ)
    (P N : List (Point 2)) :
    aggregate G (residual G Δ u v s) P N =
      2 ^ (P.length + N.length) * (s ^ (2 * Δ) *
        (three G P N u v s - reference G u v s * value G [0] [] P N)) := by
  simp only [aggregate, residual, three, value, blend, List.cons_append, List.nil_append]
  simp only [mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp

theorem residual_tendsto (hc : Channel ν z K Δ c)
    (hs : (0 :: (P ++ N)).Nodup) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Tendsto (fun s => residual (reading K c) Δ u v s P N) (𝓝[>] 0) (𝓝 0) := by
  refine unpack hc.vacuum (F := residual (reading K c) Δ u v) ?_ hs
  intro X Y hXY
  have hanchor : (0 :: ([] ++ [anchor])).Nodup := by simp [anchor_ne.symm]
  have hzero : reading K c [] [anchor] = 0 := hc.unbalanced (by simp) (by simp)
  have ht := (determinant hc hXY hanchor hu hv huv).const_mul
    (2 * 2 ^ (X.length + Y.length))
  rw [mul_zero] at ht
  refine ht.congr fun s => ?_
  have hthree : three (reading K c) [] [anchor] u v s = reference (reading K c) u v s / 2 :=
    value_singleton hc.vacuum hzero [0, s • u] [s • v]
  rw [aggregate_residual, value_singleton hc.vacuum hzero, List.nil_append, anchor_pair hc,
    hthree]
  change 2 * 2 ^ (X.length + Y.length) * (s ^ (2 * Δ) *
    (1 / 2 * three (reading K c) X Y u v s -
      value (reading K c) [0] [] X Y * (reference (reading K c) u v s / 2))) = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold
end
