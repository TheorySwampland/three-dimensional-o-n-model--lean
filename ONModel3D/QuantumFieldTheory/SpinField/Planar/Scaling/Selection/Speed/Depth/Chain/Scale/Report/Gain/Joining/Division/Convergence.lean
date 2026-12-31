module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Recovery on the coupling gives convergence in measure for each
magnetic coordinate. A finite family can be tested by any bounded
continuous function of its coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open Filter MeasureTheory Reference Reflect.Readout
open QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info info_le record)
open Carrier.Spin (joint hidden visible letter word_measurable word_bounded word_integrable)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {q : Letters A}

open Recovery.Separation.Transfer (Square)
open scoped BoundedContinuousFunction

variable {Ξ I : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {Y : I → ℕ → Ξ → ℝ} {X : I → Ξ → ℝ}

private theorem converge {Y : ℕ → Ξ → ℝ} {X : Ξ → ℝ}
    (h : Square ν Y X) : TendstoInMeasure ν Y atTop X := by
  let F (n : ℕ) := (h.varying n).toLp (Y n)
  have hl : Tendsto F atTop (𝓝 (h.fixed.toLp X)) :=
    (Recovery.Plane.Transport.tendsto_iff
      (fun n => (h.varying n).coeFn_toLp) h.fixed.coeFn_toLp).mpr h
  exact (tendstoInMeasure_of_tendsto_Lp hl).congr
    (fun n => (h.varying n).coeFn_toLp) h.fixed.coeFn_toLp

private theorem extract (h : ∀ i, TendstoInMeasure ν (Y i) atTop (X i)) (s : Finset I) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ x ∂ν, ∀ i ∈ s,
      Tendsto (fun n => Y i (j n) x) atTop (𝓝 (X i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,.of_forall fun _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨j,hj,hj'⟩ := ih
    obtain ⟨k,hk,hk'⟩ := ((h i).comp hj.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨j ∘ k,hj.comp hk,?_⟩
    filter_upwards [hj',hk'] with x hx hx' l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact hx'
    exact (hx l hl).comp hk.tendsto_atTop

theorem continuous_test [Fintype I] [IsFiniteMeasure ν]
    (h : ∀ i, Square ν (Y i) (X i)) (P : (I → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, (P (fun i => Y i n x) - P (fun i => X i x))^2 ∂ν)
      atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun j hj => ?_
  obtain ⟨k,_,hk⟩ := extract (Y := fun i n => Y i (j n))
    (fun i => (converge (h i)).comp hj) Finset.univ
  let D (n : ℕ) (x : Ξ) := (P (fun i => Y i (j (k n)) x) - P (fun i => X i x))^2
  have hd (n : ℕ) : AEStronglyMeasurable (D n) ν := by
    have ha : AEMeasurable (fun x i => Y i (j (k n)) x) ν := aemeasurable_pi_iff.mpr
      (fun i => ((h i).varying (j (k n))).aestronglyMeasurable.aemeasurable)
    have hb : AEMeasurable (fun x i => X i x) ν := aemeasurable_pi_iff.mpr
      (fun i => (h i).fixed.aestronglyMeasurable.aemeasurable)
    exact (((P.continuous.measurable.comp_aemeasurable ha).sub
      (P.continuous.measurable.comp_aemeasurable hb)).pow_const 2).aestronglyMeasurable
  have he (n : ℕ) (x : Ξ) : ‖D n x‖ ≤ (‖P‖+‖P‖)^2 := by
    unfold D
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
      (add_le_add (P.norm_coe_le_norm _) (P.norm_coe_le_norm _))) _
  have hl : ∀ᵐ x ∂ν, Tendsto (fun n => D n x) atTop (𝓝 0) := by
    filter_upwards [hk] with x hx
    have hp : Tendsto (fun n => P (fun i => Y i (j (k n)) x)) atTop (𝓝 (P (fun i => X i x))) := (P.continuous.tendsto (fun i => X i x)).comp
      (tendsto_pi_nhds.mpr (fun i => hx i (Finset.mem_univ _)))
    simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using
      (hp.sub (tendsto_const_nhds (x := P (fun i => X i x)))).pow 2
  have hs := tendsto_integral_of_dominated_convergence (F := D) (f := fun _ => 0)
    (fun _ => (‖P‖+‖P‖)^2) hd (integrable_const _) (fun n => .of_forall (he n)) hl
  rw [integral_zero] at hs
  exact ⟨k,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
