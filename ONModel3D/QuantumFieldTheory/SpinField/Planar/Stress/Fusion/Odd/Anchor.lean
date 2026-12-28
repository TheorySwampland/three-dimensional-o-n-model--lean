module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Determinant

/-!
# Removing the exterior assignments

For charge one, the comparison with a fixed single negative leg
leaves a single reference coefficient independent of the exterior.
The induction over the exterior assignments includes the empty word.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open Fold (Words aggregate value anchor one)
open scoped Topology

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
    {A B P N P' N' : List (Point 2)} {b H D : ℝ} {d : ℕ}

def reference (G : Words) (A B : List (Point 2)) (s : ℝ) : ℝ :=
  G (shrink s A) (shrink s B ++ [anchor])

def residual (G : Words) (Δ : ℝ) (A B : List (Point 2)) (s : ℝ)
    (P N : List (Point 2)) : ℝ :=
  (s ^ (2*Δ)) ^ B.length *
    (G (shrink s A ++ P) (shrink s B ++ N) - reference G A B s * G (0::P) N)

theorem aggregate_residual (G : Words) (Δ : ℝ) (A B : List (Point 2)) (s : ℝ)
    (P N : List (Point 2)) :
    aggregate G (residual G Δ A B s) P N =
      2 ^ (P.length + N.length) * ((s ^ (2 * Δ)) ^ B.length *
        (many G P N A B s - reference G A B s * value G [0] [] P N)) := by
  simp only [aggregate, residual, many, value, blend, List.cons_append, List.nil_append]
  simp only [mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp

theorem residual_tendsto (hc : Channel ν z K Δ c)
    (hs : (0 :: (P ++ N)).Nodup) (ha : (A ++ B).Nodup) (hlen : A.length = B.length + 1) :
    Tendsto (fun s => residual (reading K c) Δ A B s P N) (𝓝[>] 0) (𝓝 0) := by
  refine Fold.unpack hc.vacuum (F := residual (reading K c) Δ A B) ?_ hs
  intro X Y hXY
  have hanchor : (0 :: ([] ++ [anchor])).Nodup := by simp [Fold.anchor_ne.symm]
  have hzero : reading K c [] [anchor] = 0 := hc.unbalanced (by simp) (by simp)
  have ht := (determinant hc hXY hanchor ha hlen).const_mul
    (2 * 2 ^ (X.length + Y.length))
  rw [mul_zero] at ht
  refine ht.congr fun s => ?_
  have hm : many (reading K c) [] [anchor] A B s = reference (reading K c) A B s / 2 :=
    Fold.value_singleton hc.vacuum hzero (shrink s A) (shrink s B)
  rw [aggregate_residual, Fold.value_singleton hc.vacuum hzero, List.nil_append,
    Fold.anchor_pair hc, hm]
  change 2 * 2 ^ (X.length + Y.length) * ((s ^ (2 * Δ)) ^ B.length *
    (1 / 2 * many (reading K c) X Y A B s -
      value (reading K c) [0] [] X Y * (reference (reading K c) A B s / 2))) = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
