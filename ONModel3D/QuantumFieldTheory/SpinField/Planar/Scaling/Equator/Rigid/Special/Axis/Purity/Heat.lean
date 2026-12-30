module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The transfer step of the physical plane is the transition between the
planes of the wall readings. Turning the plane exchanges the two axes and
the direction of the step, and both conditional expectations agree. Physical
heat is therefore read in the frame by the corresponding lattice time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity

open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality
open Filter MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed
open Stiffness.Markov (reindex)
open Recovery.Plane (face)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested nested_le toWhole family)
open Equator.Plane.Bridge (Config)
open Selection.Threshold (Fiber)
open Selection.Network.Eliminate.Origin.Outside (turn turn_condExp turn_preserving)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing
open Thermal.Exclusion.Detection.Positive.Cross (Space Frame backward)
open Thermal.Exclusion.Detection.Positive.Cross.Plane (shift)
open Thermal.Exclusion.Wall (vacuum)
open CenterPlane (observed observed_le)
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

include hν in
theorem law_eq : ν.toMeasure = vacuum := by
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]

include hν in
/-- A conditional expectation on the plane in the turned coordinates. -/
theorem turned_condExp {F : Config → ℝ} (hF : Integrable F ν.toMeasure) :
    ν.toMeasure[F ∘ reindex (turn 0) | face] =ᵐ[ν.toMeasure]
      (vacuum[F | observed 2 (Positive.Transfer.plane 0)]) ∘ reindex (turn 0) := by
  have h := turn_condExp hν 0 hF
  have he : ν.toMeasure[F | observed 2 (Stiffness.Markov.level 2 ((0:ℕ):ℤ))] =
      vacuum[F | observed 2 (Positive.Transfer.plane 0)] := by
    rw [law_eq hν]
  rwa [he] at h

/-- The transfer step in the coordinates of the wall readings. -/
theorem carry_forward (w : Whole ν) :
    carry hν (Plane.forward hν w) = transition (carry hν w) := by
  let S : Config → Config := StatisticalMechanics.shift (Pi.single 0 1)
  let F (σ : Config) : ℝ := (w.val (S (reindex (turn 0).symm σ))).re
  have hS : MeasurePreserving S ν.toMeasure ν.toMeasure :=
    Thermal.Bond.shift_preserves hν (Pi.single 0 1)
  have hback := back_preserving hν
  have hw : Integrable (⇑w.val ∘ S) ν.toMeasure :=
    hS.integrable_comp_of_integrable ((Lp.memLp w.val).integrable one_le_two)
  have h₁ : ⇑(Plane.forward hν w).val =ᵐ[ν.toMeasure] ν.toMeasure[⇑w.val ∘ S | face] := by
    have hc := MemLp.condExpL2_ae_eq_condExp (𝕜 := ℂ) Recovery.Plane.face_le
      (Lp.memLp (Plane.timeTranslate hν 1 w.val))
    rw [Lp.toLp_coeFn] at hc
    exact hc.trans (condExp_congr_ae (Plane.timeTranslate_ae hν 1 w.val))
  have h₂ : (fun σ => ((Plane.forward hν w).val σ).re) =ᵐ[ν.toMeasure]
      ν.toMeasure[F ∘ reindex (turn 0) | face] := by
    have hc := Complex.reCLM.comp_condExp_comm (m := face) hw
    refine (h₁.fun_comp Complex.re).trans (hc.trans (.of_eq ?_))
    congr 1
    funext σ
    change (w.val (S σ)).re = (w.val (S (reindex (turn 0).symm (reindex (turn 0) σ)))).re
    congr 4
    funext x
    change σ x = σ (turn 0 ((turn 0).symm x))
    rw [Equiv.apply_symm_apply]
  have hF : Integrable F ν.toMeasure := by
    have hb : MeasurePreserving (reindex (N := 2) (turn 0).symm) ν.toMeasure ν.toMeasure := by
      have h := hback
      rwa [← law_eq hν] at h
    exact (hb.integrable_comp_of_integrable hw.re)
  have h₃ := h₂.trans (turned_condExp hν hF)
  have h₄ : ⇑(carry hν (Plane.forward hν w)) =ᵐ[vacuum]
      vacuum[F | observed 2 (Positive.Transfer.plane 0)] := by
    refine (carry_ae hν _).trans ?_
    filter_upwards [hback.quasiMeasurePreserving.ae h₃] with σ hσ
    refine hσ.trans ?_
    change vacuum[F | observed 2 (Positive.Transfer.plane 0)]
      (reindex (turn 0) (reindex (turn 0).symm σ)) = _
    congr 1
    funext x
    change σ ((turn 0).symm (turn 0 x)) = σ x
    rw [Equiv.symm_apply_apply]
  have h₅ : ⇑(transition (carry hν w)) =ᵐ[vacuum]
      vacuum[F | observed 2 (Positive.Transfer.plane 0)] := by
    have hc := MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (observed_le 2 (Positive.Transfer.plane 0))
      (Lp.memLp (shift (carry hν w)))
    rw [Lp.toLp_coeFn] at hc
    refine hc.trans (condExp_congr_ae ((Lp.coeFn_compMeasurePreserving _ (backward 1)).trans ?_))
    filter_upwards [(backward 1).quasiMeasurePreserving.ae (carry_ae hν w)] with σ hσ
    refine hσ.trans ?_
    change (w.val (reindex (turn 0).symm (reindex (Positive.Transfer.move 1).symm σ))).re = F σ
    change _ = (w.val (S (reindex (turn 0).symm σ))).re
    congr 2
    funext x
    change σ ((Positive.Transfer.move 1).symm ((turn 0).symm x)) = σ ((turn 0).symm (_ + _))
    congr 1
    funext i
    fin_cases i <;> simp [Positive.Transfer.move,
      Selection.Network.Eliminate.Origin.Outside.turn_symm_apply]
    ring
  exact Lp.ext (h₄.trans h₅.symm)

theorem carry_step (k : ℕ) (w : Whole ν) :
    carry hν ((Plane.step hν ^ k) w) = (transition ^ (2*k)) (carry hν w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, show Plane.step hν w =
      Plane.forward hν (Plane.forward hν w) from rfl, carry_forward, carry_forward,
      show 2*(k+1) = 2*k+1+1 by ring, pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {P : Fiber} {j : P.E → Hilbert hν (nested_le U hW) ht}
    (hj : Realizes (Reality.plane hν (nested_le U hW) ht) P j)

/-- Physical heat for the time s is read by twice the number of transfer steps. -/
theorem frame_heat {s : ℝ} (hs : 0 < s) {z w : P.E}
    (hw : j w = Plane.time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) (j z)) :
    Advances (frame hν hW ht hj) (frame hν hW ht hj) (fun i => 2 * Plane.count t s i) z w := by
  let A := Plane.wholePower (Plane.step hν) (Plane.step_norm hν) (Plane.count t s)
  let ξ := chosen ht (toWhole hν hW ht (j z))
  have hv : toWhole hν hW ht (j w) = Ultra.vector U (Ultra.act A ξ) := by
    rw [hw, Plane.toWhole_heat hν hW ht hs, ← Ultra.operator_vector, chosen_spec]
  refine (reading_close hν ht hv).congr fun i => ?_
  change dist (carry hν ((Plane.step hν ^ Plane.count t s i) (ξ.val i))) _ =
    dist ((transition ^ (2 * Plane.count t s i)) (carry hν (ξ.val i))) _
  rw [carry_step]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity
end
