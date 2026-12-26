module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Deficit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound

/-! Absorb the two mixed terms before passing to the limit. This only
requires the single-mark expansion and the positive quadratic form
at the original lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open Filter NonGaussian QFTInfra.Foundation
open Cloud (Stage cluster cluster_le spot atom)
open Replica.Free (Dose)
open Collision.Ring (factor)
open Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {v y w : Point 2} {u α M t : ℝ}

def penalty (M : ℝ) := 8 * Replica.Layer.penalty 2 1 * M^2 * 32^4

theorem penalty_nonneg (M : ℝ) : 0 ≤ penalty M := by
  have := Replica.Layer.penalty_nonneg 2 zero_le_one
  unfold penalty
  positivity

theorem retain (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    {X V Y W : Dose} (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : 0 ≤ Y) (hw : 0 ≤ W)
    (ht : 0 < t) :
    t * deficit ν z n X X V W * edge ν z n Y W ≤
      t * gain ν z n X V Y W + deficit ν z n X X V Y * edge ν z n V W +
      2 * t^2 * edge ν z n X W ^ 2 * edge ν z n Y W := by
  have hd := deficit_nonneg hν z n hx hx hv hy
  have hZ := (deficit_sq hν z n X W hv hy).trans (mul_le_mul_of_nonneg_left
    (deficit_le hν z n hw hv hy) hd)
  rw [edge_comm ν z n W V,edge_comm ν z n W Y,mul_assoc 2] at hZ
  have hV := edge_nonneg hν z n hv hw
  have hY := edge_nonneg hν z n hy hw
  have h' := absorb (t := t) (c := edge ν z n X W) hd hV hY (by
    simpa only [mul_assoc] using hZ)
  rw [gain,edge_comm ν z n W V,edge_comm ν z n W Y]
  linarith only [h',mul_nonneg ht.le (mul_nonneg (deficit_nonneg hν z n hx hx hy hw) hV)]

theorem Setting.retained (hs : Setting y v u α) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Ring.Capacity ν z Δ 256 M)
    (ht : 0 < t) (hsmall : M * t ≤ 1/8) :
    ∃ (i : Stage → Site) (w : Point 2), w ∈ (patch Δ v u α).region ∧
      Tendsto (fun a : Stage => point a.2 (i a)) (cluster : Filter Stage) (𝓝 w) ∧
      ∀ᶠ a in (cluster : Filter Stage),
        let X := spot 0 a
        let V := spot v a
        let Y := spot y a
        let W := atom (i a)
        let K := powerKernel Δ v (point a.2 (i a))
        let D := deficit ν z a.2 X X V Y
        t * deficit ν z a.2 X X V W * edge ν z a.2 Y W ≤
          K * (D + penalty M * t^2 * factor Δ (α*u)) + D * edge ν z a.2 V W +
            2 * t^2 * edge ν z a.2 X W ^ 2 * edge ν z a.2 Y W := by
  obtain ⟨i,w,hw,hi,hsel⟩ := hs.select Δ fun a j =>
    gain ν z a.2 (spot 0 a) (spot v a) (spot y a) (atom j)
  refine ⟨i,w,hw,hi,?_⟩
  filter_upwards [hsel,(hs.upper h.toRegular hg hc ht hsmall).filter_mono cluster_le] with a hm hu
  dsimp only
  have hn (x) := (Cloud.cube_prob a.2 x a.1).1
  refine (retain h.free z a.2 (hn 0) (hn v) (hn y) (Cloud.atom_nonneg _) ht).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have hk : 0 ≤ powerKernel Δ v (point a.2 (i a)) :=
    Real.rpow_nonneg ((norm_nonneg _).trans (norm_le_radius _)) _
  refine (mul_le_mul_of_nonneg_left hm ht.le).trans ?_
  rw [mul_left_comm t]
  refine mul_le_mul_of_nonneg_left (hu.trans_eq ?_) hk
  unfold penalty
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
end
