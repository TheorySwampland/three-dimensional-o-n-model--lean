module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Step
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! An absolutely summable sequence of integrated increments gives a
pointwise limit off a null set. On that set use the first updated law,
which has exactly the same uniform lower bound as the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor

open Reference MeasureTheory UniqueCFT.Report Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m : ℕ} {Δ : ℝ} {K : Channel (width m) A}

private theorem convergence (X : ℕ → Reader A) (a : A)
    (h : Summable fun n : ℕ => ∫ ω, |((X (n+2)).law ω).mass a -
      ((X (n+1)).law ω).mass a| ∂μ.toMeasure) :
    ∀ᵐ ω ∂μ.toMeasure, ∃ t, Tendsto (fun n => ((X n).law ω).mass a) atTop (𝓝 t) := by
  let f := fun n ω => ((X (n+2)).law ω).mass a - ((X (n+1)).law ω).mass a
  have hm (n) : Measurable (f n) :=
    ((X _).measurable a).sub ((X _).measurable a)
  have hi (n) : Integrable (f n) μ.toMeasure := by
    refine (integrable_const (μ := μ.toMeasure) (2:ℝ)).mono' (hm n).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (((X _).law ω).positive a).le,
      Real.norm_of_nonneg (((X _).law ω).positive a).le]
    exact (add_le_add (((X _).law ω).le_one a) (((X _).law ω).le_one a)).trans_eq (by norm_num)
  have hs : Summable fun n => ∫ ω, ‖f n ω‖ ∂μ.toMeasure := by
    simpa only [Real.norm_eq_abs,f] using h
  have he : ∑' n, ∫⁻ ω, ‖f n ω‖ₑ ∂μ.toMeasure ≠ ∞ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have hm' n : AEMeasurable (fun ω => ‖f n ω‖ₑ) μ.toMeasure := (hm n).eNorm.aemeasurable
  rw [← lintegral_tsum hm'] at he
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm') he] with ω hω
  have hd : Summable fun n => dist (((X (n+1)).law ω).mass a) (((X (n+2)).law ω).mass a) := by
    have ht : Summable fun n => (↑‖f n ω‖₊ : ℝ) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hω.ne
    apply (summable_congr _).mp ht
    intro n
    rw [dist_comm,dist_eq_norm]
    rfl
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hd)
  exact ⟨x,(tendsto_add_atTop_iff_nat 1).mp hx⟩

theorem limit (X : ℕ → Reader A)
    (h : ∀ a : A, Summable fun n : ℕ => ∫ ω, |((X (n+2)).law ω).mass a -
      ((X (n+1)).law ω).mass a| ∂μ.toMeasure)
    {κ : ℝ} (hκ : 0 < κ) (hl : ∀ n : ℕ, ∀ ω a, κ ≤ ((X (n+1)).law ω).mass a) :
    ∃ W : Reader A, (∀ᵐ ω ∂μ.toMeasure, ∀ a, Tendsto (fun n =>
      ((X n).law ω).mass a) atTop (𝓝 ((W.law ω).mass a))) ∧
      (∀ ω a, κ ≤ (W.law ω).mass a) ∧
      ∀ M : MeasurableSpace (Field 2),
        (∀ (n : ℕ) (a : A), Measurable[M] fun ω => ((X (n+1)).law ω).mass a) →
          ∀ a, Measurable[M] fun ω => (W.law ω).mass a := by
  have ht := ae_all_iff.mpr (fun a => convergence (μ := μ) X a (h a))
  let s := {ω : Field 2 | ¬∀ a, ∃ t, Tendsto (fun n : ℕ =>
    ((X (n+1)).law ω).mass a) atTop (𝓝 t)}
  have hz : μ.toMeasure s = 0 := by
    refine ae_iff.mp (ht.mono fun ω hω a => ?_)
    obtain ⟨t,ht⟩ := hω a
    exact ⟨t,(tendsto_add_atTop_iff_nat 1).mpr ht⟩
  let Y (n : ℕ) (ω : Field 2) := if ω ∈ s then (X 1).law ω else (X n).law ω
  have hv (ω : Field 2) (a : A) : ∃ t, Tendsto (fun n => (Y n ω).mass a) atTop (𝓝 t) := by
    by_cases hw : ω ∈ s
    · exact ⟨((X 1).law ω).mass a,by simp only [Y,ite_eq_left hw]; exact tendsto_const_nhds⟩
    obtain ⟨t,hx⟩ :=
      (show ∀ a, ∃ t, Tendsto (fun n => ((X (n+1)).law ω).mass a) atTop (𝓝 t) from
        not_not.mp hw) a
    exact ⟨t,by simpa only [Y,ite_eq_right hw] using (tendsto_add_atTop_iff_nat 1).mp hx⟩
  choose v hv using hv
  have hl' (ω a) : κ ≤ v ω a := by
    refine ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr (hv ω a)) (.of_forall fun n => ?_)
    by_cases hw : ω ∈ s
    · simpa only [Y,ite_eq_left hw] using hl 0 ω a
    simpa only [Y,ite_eq_right hw] using hl n ω a
  let L (ω) : Law A := {
    mass := v ω
    positive := fun a => hκ.trans_le (hl' ω a)
    total := tendsto_nhds_unique (tendsto_finsetSum _ fun a _ => hv ω a)
      (by simp only [Law.total]; exact tendsto_const_nhds) }
  have hm' (M : MeasurableSpace (Field 2))
      (hr : ∀ (n : ℕ) (a : A), Measurable[M] fun ω => ((X (n+1)).law ω).mass a) (a : A) :
      Measurable[M] fun ω => (L ω).mass a := by
    let _ : MeasurableSpace (Field 2) := M
    have hm : MeasurableSet s := by
      refine MeasurableSet.compl (s := {ω : Field 2 | ∀ a, ∃ t, Tendsto
        (fun n : ℕ => ((X (n+1)).law ω).mass a) atTop (𝓝 t)}) ?_
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_exists_tendsto
        (l := atTop) (fun n => hr n j)
    apply measurable_of_tendsto_metrizable (f := fun n ω => (Y (n+1) ω).mass a)
    · intro n
      rw [show (fun ω => (Y (n+1) ω).mass a) = s.piecewise
        (fun ω => ((X 1).law ω).mass a) (fun ω => ((X (n+1)).law ω).mass a) by
          funext ω
          by_cases hw : ω ∈ s <;> simp [Y,hw,Set.piecewise]]
      exact (hr 0 a).piecewise hm (hr n a)
    exact tendsto_pi_nhds.mpr fun ω => (tendsto_add_atTop_iff_nat 1).mpr (hv ω a)
  refine ⟨⟨L,hm' _ fun n a => (X _).measurable a⟩,?_,hl',hm'⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with ω hw
  intro a
  simpa only [Y,ite_eq_right hw] using hv ω a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor
end
