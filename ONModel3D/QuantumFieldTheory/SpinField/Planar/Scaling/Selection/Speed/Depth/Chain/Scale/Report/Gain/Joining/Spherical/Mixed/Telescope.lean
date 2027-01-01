module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Tail
import Mathlib.Tactic.Abel

/-! A transported chain is the ordinary chain plus one error per
possible cutting level. Each error has a standard outer segment
and an intact inner segment in the original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
  (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
  (B : Spacing) (q : Sphere)

theorem telescope (x : ℕ → Space J) (n : ℕ) :
    x n = packet b L D B q n (x 0) +
      ∑ i ∈ range n, tail b L D B q n i
        (x (i+1) - erase b L D (Book.sphere B q i) (x i)) := by
  induction n with
  | zero => rw [sum_range_zero,add_zero]; rfl
  | succ n ih =>
    rw [sum_range_succ,tail_last,packet,LinearMap.comp_apply]
    have hs := congrArg (erase b L D (Book.sphere B q n)) ih
    rw [map_add,map_sum] at hs
    have ht := sum_congr (s₁ := range n) (s₂ := range n) rfl fun i hi =>
      tail_succ b L D B q (mem_range.mp hi)
        (x (i+1) - erase b L D (Book.sphere B q i) (x i))
    rw [ht,← add_assoc,← hs]
    abel

variable (z w : Atlas.Space)

def source (M : Space J →ₗ[J] J) (x : Space J) (n : ℕ) :=
  lift J z w (b.packet M D B q x n)

def changeAt (M : Space J →ₗ[J] J) (x : Space J) (i : ℕ) :=
  source b D B q z w M x (i+1) -
    erase b L D (Book.sphere B (move z w q) i) (source b D B q z w M x i)

theorem packet_change (M : Space J →ₗ[J] J) (x : Space J) (n : ℕ) :
    lift J z w (b.packet M D B q x n) =
      b.packet L D B (move z w q) (lift J z w x) n +
        ∑ i ∈ range n, tail b L D B (move z w q) n i (changeAt b L D B q z w M x i) := by
  rw [← packet_apply b L D B (move z w q)]
  exact telescope b L D B (move z w q) (source b D B q z w M x) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
