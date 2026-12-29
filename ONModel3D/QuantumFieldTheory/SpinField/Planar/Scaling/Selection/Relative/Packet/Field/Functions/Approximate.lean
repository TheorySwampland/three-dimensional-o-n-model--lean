module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Functions.Reading

/-! Approximation of a single private-letter probability by bounded cylinders, with almost sure convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Filter Critical Recovery.Smooth.Exterior QFTInfra.Foundation
open Recovery.Layer.Match Recovery.Letter.Restart.Symmetry
open Meet.Restart.Tagged.Omit
open scoped Topology Classical
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ a : ℝ} {W : Reader A}
  {φ : Group3 →* Equiv.Perm A}
open Thermal.Exclusion.Wall.Separation Thermal.Exclusion.Wall.Separation.Patch

theorem Inside.cylinder (h : Inside W a) (μ : FieldLaw 2) (b : A) :
    ∃ F : ℕ → Field 2 → ℝ, (∀ n, Cylinder a (F n)) ∧ (∀ n ω, 0 ≤ F n ω) ∧
      ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun n => F n ω) atTop (𝓝 ((W.law ω).mass b)) := by
  let y := fun ω => (W.law ω).mass b
  have hm : Measurable y := W.measurable b
  have hb (ω) : y ω ∈ Set.Icc (0:ℝ) 1 := ⟨((W.law ω).positive b).le,(W.law ω).le_one b⟩
  have hs : Seen μ (core a) y := ⟨y,h b,EventuallyEq.rfl⟩
  choose F hF using fun n : ℕ => hs.score hm hb (show 0 < 1/((n:ℝ)+1) by positivity)
  let d := fun n ω => |y ω - exteriorTest (F n) ω|
  have hi : Integrable y μ.toMeasure := .of_bound hm.aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_of_nonneg (hb ω).1).trans_le (hb ω).2)
  have hd (n) : Integrable (d n) μ.toMeasure :=
    (hi.sub' ((exteriorTest (F n)).integrable _)).abs
  have hz : Tendsto (fun n => ∫ ω, d n ω ∂μ.toMeasure) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => (hF n).le)
  have ht : TendstoInMeasure μ.toMeasure d atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1:ENNReal) ≠ 0)
    have he := ENNReal.tendsto_ofReal hz
    rw [ENNReal.ofReal_zero] at he
    refine he.congr fun n => ?_
    have hp : 0 ≤ d n := fun ω => abs_nonneg _
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm (hd n).aestronglyMeasurable,
      lintegral_eNorm_of_nonneg hp]
    exact ofReal_integral_eq_lintegral_ofReal (hd n) (.of_forall hp)
  obtain ⟨s,_,hs⟩ := ht.exists_seq_tendsto_ae
  refine ⟨fun n => exteriorTest (F (s n)),fun _ => Cylinder.decision _,
    fun n ω => ((F (s n)).bound (record _ ω)).1,?_⟩
  filter_upwards [hs] with ω hω
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq,abs_sub_comm _ (y ω),Pi.zero_apply,d,y] using hω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
