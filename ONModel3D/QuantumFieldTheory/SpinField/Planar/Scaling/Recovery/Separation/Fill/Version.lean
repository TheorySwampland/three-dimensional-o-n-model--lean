module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Recovering a regional observation from versions of
its compact magnetic readings on a smaller measurable space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill

open MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (Window info record)
open scoped Topology

theorem version {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} {F : Ω → ℝ} {Z : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable[m] (Z n))
    (hi : ∀ n, Integrable (fun x => (F x - Z n x)^2) μ)
    (ht : Tendsto (fun n => ∫ x, (F x - Z n x)^2 ∂μ) atTop (𝓝 0)) :
    ∃ G : Ω → ℝ, Measurable[m] G ∧ F =ᵐ[μ] G := by
  have hh : TendstoInMeasure μ Z atTop F := by
    refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
    have hb := ht.div_const (ε^2)
    rw [zero_div] at hb
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hb
    have hp := sq_pos_of_pos hε
    rw [le_div_iff₀ hp,mul_comm]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hp.le).trans
      (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi n) _)
    intro x hx
    change ε ≤ ‖Z n x - F x‖ at hx
    rw [Real.norm_eq_abs,abs_sub_comm] at hx
    exact (pow_le_pow_left₀ hε.le hx 2).trans_eq (sq_abs _)
  obtain ⟨p,_,hp⟩ := hh.exists_seq_tendsto_ae
  refine ⟨fun x => limUnder atTop (fun j => Z (p j) x),?_,hp.mono fun _ h => h.limUnder_eq.symm⟩
  let _ : MeasurableSpace Ω := m
  exact (StronglyMeasurable.limUnder (l := atTop) (f := fun j => Z (p j))
    (fun j => (hm (p j)).stronglyMeasurable)).measurable

theorem generate {W : Set (Point 2)} {μ : FieldLaw 2} {D : ℕ → Set (Point 2)}
    (hv : ∀ f : Window W, ∃ G : Field 2 → ℝ,
      Measurable[⨆ n, info (D n)] G ∧ (fun ω : Field 2 => ω f.val) =ᵐ[μ.toMeasure] G)
    (F : Field 2 → ℝ) (hF : Measurable[info W] F) :
    ∃ G : Field 2 → ℝ, Measurable[⨆ n, info (D n)] G ∧ F =ᵐ[μ.toMeasure] G := by
  obtain ⟨I,hI,hi⟩ := Block.probes W
  let := hI.to_subtype
  let read (ω : Field 2) (i : I) := ω i.val.val
  have ha : info W ≤ MeasurableSpace.comap read inferInstance := by
    let _ : MeasurableSpace (Field 2) := MeasurableSpace.comap read inferInstance
    apply Measurable.comap_le
    refine Measurable.of_eval fun f => ?_
    obtain ⟨q,hq,he⟩ := Block.factor hI hi f
    have heq : (fun ω => record W ω f) = q ∘ read := funext fun ω => (he ω).symm
    rw [heq]
    exact hq.comp (comap_measurable read)
  obtain ⟨q,hq,he⟩ := (hF.mono ha le_rfl).exists_eq_measurable_comp
  choose Z hm hz using fun i : I => hv i.val
  refine ⟨fun ω => q (fun i => Z i ω),?_,?_⟩
  · let _ : MeasurableSpace (Field 2) := ⨆ n, info (D n)
    exact hq.comp (Measurable.of_eval hm)
  rw [he]
  filter_upwards [ae_all_iff.mpr hz] with ω hω
  exact congrArg q (funext hω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill
end
