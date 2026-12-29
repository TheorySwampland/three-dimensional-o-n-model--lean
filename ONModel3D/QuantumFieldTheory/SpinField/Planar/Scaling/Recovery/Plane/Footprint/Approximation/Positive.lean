module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move.Field
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Level.Strong
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Norm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain

/-! Moving a completed patch reading a short time into the upper
half-space gives bounded cylinder approximations at any positive width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Approximation

open Critical Filter MeasureTheory QFTInfra.Foundation
open Scaling.Selection.Letter.Packet.Field.Annulus (move move_info)
open Separation.Transfer (Square)
open Strong.Exterior (Cylinder)
open Strong.Magnetic (info)
open scoped Topology

variable {μ : FieldLaw 2} {K : Set ℂ}

private theorem read_shifted {X : Field 2 → ℝ} (hX : Integrable X μ.toMeasure)
    (hx : AEStronglyMeasurable[patchGerm μ K] X μ.toMeasure)
    {s d : ℝ} (hs : 0 < s) (hfit : s+s/2 ≤ d)
    (hm : MeasurePreserving (move (timeStep s)) μ.toMeasure μ.toMeasure) :
    AEStronglyMeasurable[info (positiveTube K d)] (X ∘ move (timeStep s)) μ.toMeasure := by
  obtain ⟨f,hf,he⟩ := read_neighborhood (half_pos hs) hX hx
  have hlocal := move_info (timeStep s) (fun _ hy => shifted_subset (K := K) hs hfit hy)
  exact ⟨f ∘ move (timeStep s), (hf.measurable.comp hlocal).stronglyMeasurable,
    hm.quasiMeasurePreserving.ae_eq_comp he⟩

/-- A unit-bounded patch reading can be approximated at every prescribed positive width. -/
theorem positive_dense (hm : ∀ u, MeasurePreserving (move u) μ.toMeasure μ.toMeasure)
    (X : Lp ℝ 2 μ.toMeasure) (hx : AEStronglyMeasurable[patchGerm μ K] X μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ 1) {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ Y : Field 2 → ℝ, Cylinder (positiveTube K d) Y ∧ (∀ ω, |Y ω| ≤ 1) ∧
      (∫ ω, (X ω-Y ω)^2 ∂μ.toMeasure) < ε := by
  let s (n : ℕ) : ℝ := (d/4)*(1/((n:ℝ)+1))
  have hs : ∀ n, 0 < s n := fun n => by dsimp [s]; positivity
  have hfit : ∀ n, s n + s n/2 ≤ d := by
    intro n
    have hu : (1:ℝ)/((n:ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr
        (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hs' : s n ≤ d/4 := mul_le_of_le_one_right (by positivity) hu
    linarith only [hs',hd]
  have ht : Tendsto s atTop (𝓝 0) := by
    simpa only [s,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (d/4)
  have ht' : Tendsto (fun n => timeStep (s n)) atTop (𝓝 0) := by
    change Tendsto (timeStep ∘ s) atTop (𝓝 0)
    simpa only [timeStep_zero] using (continuous_timeStep.tendsto 0).comp ht
  have hsq : Square μ.toMeasure (fun n => ⇑X ∘ move (timeStep (s n))) X :=
    (Plane.Transport.tendsto_iff (u := fun n => Lp.compMeasurePreservingₗᵢ ℝ _ (hm (timeStep (s n))) X)
      (fun n => Lp.coeFn_compMeasurePreserving X (hm (timeStep (s n)))) EventuallyEq.rfl).mp
      (Plane.Level.strong hm ht' X)
  obtain ⟨n,hn⟩ := (hsq.limit.eventually_lt_const (show 0 < ε/8 by positivity)).exists
  let H := ⇑X ∘ move (timeStep (s n))
  have hH := hsq.varying n
  obtain ⟨Y,hY,hy,he⟩ := dense_bounded
    (read_shifted ((Lp.memLp X).integrable (by norm_num)) hx (hs n) (hfit n) (hm _))
    hH ((hm _).quasiMeasurePreserving.ae hb) (show 0 < ε/8 by positivity)
  have herror := Strong.Coupling.chain (Lp.memLp X) hH hH (hY.memLp _)
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,add_zero] at herror
  have hfirst : (∫ ω, (X ω-H ω)^2 ∂μ.toMeasure) < ε/8 := by
    convert hn using 2
    exact sub_sq_comm _ _
  exact ⟨Y,hY,hy,by linarith only [herror,hfirst,he,hε]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Approximation
end
