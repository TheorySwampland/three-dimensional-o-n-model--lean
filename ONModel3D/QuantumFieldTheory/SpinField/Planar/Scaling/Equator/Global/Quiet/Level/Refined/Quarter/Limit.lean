module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Product
import Mathlib.Tactic.Positivity

/-! At a common exponential scale the pairing passes through
mean-square limits on both sides. This removes the clipping before
taking the limit in the number of angles. -/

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

def Reads (j : space Q →ₗᵢ[ℂ] H) (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (X : Lp ℝ 2 Q.toMeasure) : Prop :=
  ∀ (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => exp (turn ht hr X w)) 2 Q.toMeasure),
    Pairs h h' (j (expVector hx)) (j (expVector hy)) 1

theorem Reads.limit {Z : ℕ → Lp ℝ 2 Q.toMeasure}
    (hz : ∀ n, Reads j h h' ht hr (Z n)) (hσ : 0 < σ)
    (hu : ∀ n, Tame Q.toMeasure rate σ (Z n)) (hl : Tendsto Z atTop (𝓝 X)) :
    Reads j h h' ht hr X := by
  have hx : Tame Q.toMeasure rate σ X :=
    (Polar.tame_closed Q σ).mem_of_tendsto hl (.of_forall hu)
  have hv := Polar.expVector_tendsto hσ hu hx hl j
  have hw := Polar.expVector_tendsto (Y := fun n => turn ht hr (Z n))
    (mul_pos two_pos hσ) (fun n => turn_tame ht hr (hu n)) (turn_tame ht hr hx)
    (((turn ht hr).continuous.tendsto _).comp hl) j
  intro ha hb A hA
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hv.inner (𝕜 := ℂ) ((A.continuous.tendsto _).comp hv)).const_mul ((1:ℝ):ℂ))
    (tendsto_const_nhds.inner (𝕜 := ℂ) hw) (.of_forall fun n => ?_)
  exact hz n _ _ A hA

theorem clipped (hΩ : j (vacuum Q) = Ω) (he : AngleReach j (standard h h') ht)
    (hN : 0 < N) (hσ : 0 < σ) (hf : ∀ i, Fixed (U i) Q) (ha : ∀ i, RayAction M j (U i))
    (hu : ∀ i, Tame Q.toMeasure rate σ (U i)) :
    Reads j h h' ht hr (total (rotated ht (2*π) U)) := by
  let V := rotated ht (2*π) U
  have hv := Fan.rotated_tame ht (2*π) hu
  let Z (n : ℕ) := total (fun i => cap (Nat.cast_nonneg (α := ℝ) n) (V i))
  refine Reads.limit (Z := Z) (fun n => product_pair hΩ he hN (Nat.cast_nonneg n) hf ha)
    (mul_pos pi_pos hσ) (fun n => Fan.total_cap_tame hN (Nat.cast_nonneg n) hv) ?_
  have hh : Tendsto (fun n : ℕ => 2*π*exp (σ^2/(2*rate)-(n:ℝ))) atTop (𝓝 0) := by
    have hb := ((tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (exp (σ^2/(2*rate)))).const_mul (2*π)
    simpa only [mul_zero,sub_eq_add_neg,exp_add,Function.comp_apply] using hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
  rw [norm_sub_rev]
  exact Fan.total_cap_le hN (Nat.cast_nonneg n) hσ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
