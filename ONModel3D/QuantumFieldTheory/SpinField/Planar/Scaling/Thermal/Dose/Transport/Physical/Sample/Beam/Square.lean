module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam.Axis
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A characteristic reading evaluated at two distinct positions
converges in mean square. The uniform bound survives every choice
of subsequence and both limiting coordinates use the same realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics
open Stiffness.Markov (reindex)
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Strong.Mesh (field)
open Planar.Recovery.Plane.Embedding (translate_field shifting_eval)
open Selection.Network.Eliminate.Origin.Outside (turn turn_apply)
open Selection.Letter.Packet.Field.Annulus (move)
open Thermal.Exclusion.Wall (Observable)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Thermal.Exclusion.Detection.Positive.Cross.Phase (part part_le)
open Along (flight)
open Sample.Tilt (offset offset_limit)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {Z : Ξ → Field 2}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {M : FieldLaw 2} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {s w t Δ : ℝ} (h : Realizes ν S p u M) (hS : IsRawField S)

open Planar.Recovery.Separation.Transfer (Square)

def character (e : Bool) (x : ℝ × ℝ) : ℝ :=
  part e (Complex.exp ((x.1:ℂ) * Complex.I) * Complex.exp ((x.2:ℂ) * Complex.I))

theorem continuous_character (e : Bool) : Continuous (character e) :=
  (part e).continuous.comp
    ((((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).cexp).mul
      (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).cexp))

theorem character_bound (e : Bool) (x : ℝ × ℝ) : ‖character e x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact (part_le e _).trans_eq (by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I,one_mul])

theorem character_mem (e : Bool) {X Y : Ξ → ℝ} (hx : Measurable X) (hy : Measurable Y) :
    MemLp (fun ξ => character e (X ξ,Y ξ)) 2 ρ :=
  MemLp.of_bound ((continuous_character e).measurable.comp
    (hx.prodMk hy)).aestronglyMeasurable 1 (.of_forall fun _ => character_bound e _)

theorem character_square (e : Bool) {X Y : ℕ → Ξ → ℝ} {x y : Ξ → ℝ}
    (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (hx' : Measurable x) (hy' : Measurable y)
    (hu : TendstoInMeasure ρ X atTop x) (hv : TendstoInMeasure ρ Y atTop y) :
    Square ρ (fun n ξ => character e (X n ξ,Y n ξ)) (fun ξ => character e (x ξ,y ξ)) := by
  have hf := character_mem (ρ := ρ) e hx' hy'
  have hg (n) := character_mem (ρ := ρ) e (hx n) (hy n)
  refine ⟨hf,hg,tendsto_of_subseq_tendsto fun u hu' => ?_⟩
  obtain ⟨v,hv',ha⟩ := (hu.comp hu').exists_seq_tendsto_ae
  obtain ⟨w,hw,hb⟩ := (hv.comp (hu'.comp hv'.tendsto_atTop)).exists_seq_tendsto_ae
  let D (n : ℕ) (ξ : Ξ) :=
    (character e (X (u (v (w n))) ξ,Y (u (v (w n))) ξ) - character e (x ξ,y ξ))^2
  have hs (n) : AEStronglyMeasurable (D n) ρ :=
    by
      have hD := (hg (u (v (w n)))).aestronglyMeasurable.sub hf.aestronglyMeasurable
      simp only [D,sq]
      exact hD.mul hD
  have hd (n : ℕ) (ξ : Ξ) : ‖D n ξ‖ ≤ (1+1:ℝ)^2 := by
    unfold D
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
      (add_le_add (character_bound ..) (character_bound ..))) _
  have hz : ∀ᵐ ξ ∂ρ, Tendsto (fun n => D n ξ) atTop (𝓝 0) := by
    filter_upwards [ha,hb] with ξ h₁ h₂
    have ht := ((continuous_character e).tendsto (x ξ,y ξ)).comp
      ((h₁.comp hw.tendsto_atTop).prodMk_nhds h₂)
    simpa only [D,Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0)] using
      (ht.sub_const (character e (x ξ,y ξ))).pow 2
  have hh := tendsto_integral_of_dominated_convergence (F := D) (f := fun _ => 0)
    (fun _ => (1+1:ℝ)^2) hs (integrable_const _) (fun n => .of_forall (hd n)) hz
  rw [integral_zero] at hh
  exact ⟨v ∘ w,hh⟩

def reading (e : Bool) (g f : SpinTest 2) (s w : ℝ) (ω : Field 2) :=
  character e (ω (slot g s),ω (slot f w))

theorem reading_mem (M : FieldLaw 2) (e : Bool) (g f : SpinTest 2) (s w : ℝ) :
    MemLp (reading e g f s w) 2 M.toMeasure :=
  character_mem e (continuous_eval_const _).measurable (continuous_eval_const _).measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam
end
