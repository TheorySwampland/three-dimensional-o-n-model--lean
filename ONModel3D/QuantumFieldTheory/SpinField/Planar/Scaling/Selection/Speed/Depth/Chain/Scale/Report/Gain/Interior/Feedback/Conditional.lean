module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Channel
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The actual conditional expectation on a terminal word is the corresponding finite Bayes average. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Finset MeasureTheory Reference
open Meet.Taylor (table kernel)
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (word word_measurable)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Fixed.Gap.Report (Test)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A} {q : Letters A}

private theorem integral_column (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x)
    (s : ℕ) (F : Word A (Tree.combine s r) → ℝ) (y : Word A s) :
    (∫ e in {e | word s Prod.snd e = y}, F (word (Tree.combine s r) Prod.fst e)
      ∂Tree.pair (Meet.Terminal.rule hc) q.toMeasure) =
    (table q hq (box (Tree.combine s r))).mean
      (fun x => (kernel (Meet.Terminal.support hc s) x).mass y * F x) := by
  have hF : Test F (∑ x, |F x|) := ⟨measurable_of_finite F,
    fun x => single_le_sum (fun w _ => abs_nonneg (F w)) (mem_univ x)⟩
  rw [Tree.pair_read (Meet.Terminal.rule hc) q.toMeasure hF le_rfl y, Law.mean]
  exact sum_congr rfl fun x _ => mul_assoc _ _ _

theorem conditional (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x)
    (s : ℕ) (F : Word A (Tree.combine s r) → ℝ) :
    let μ := Tree.pair (Meet.Terminal.rule hc) q.toMeasure
    let X : (Site → A) × (Site → A) → ℝ := F ∘ word (Tree.combine s r) Prod.fst
    let Z := MeasurableSpace.comap (word s Prod.snd) inferInstance
    μ[X | Z] = fun e => ((table q hq (box (Tree.combine s r))).posterior
      (kernel (Meet.Terminal.support hc s)) (word s Prod.snd e)).mean F := by
  intro μ X
  let a : (Site → A) × (Site → A) → Word A (Tree.combine s r) := word _ Prod.fst
  let b : (Site → A) × (Site → A) → Word A s := word s Prod.snd
  let P := table q hq (box (Tree.combine s r))
  let C := kernel (Meet.Terminal.support hc s)
  have ha : Measurable a := word_measurable _ measurable_fst
  have hb : Measurable b := word_measurable _ measurable_snd
  have hX : Integrable X μ := by
    change Integrable (F ∘ a) μ
    exact (integrable_map_measure (measurable_of_finite F).aestronglyMeasurable ha.aemeasurable).mp
      Integrable.of_finite
  intro Z
  funext e
  let y := b e
  let E := {e' | b e' = y}
  have hE : MeasurableSet[Z] E := comap_measurable b (measurableSet_singleton y)
  have hEZ : Z ≤ (Prod.instMeasurableSpace : MeasurableSpace ((Site → A) × (Site → A))) := hb.comap_le
  have hμ : μ.real E = (P.bind C).mass y := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one, Law.bind_mass] using
      integral_column hc hq s (fun _ => 1) y
  have hmeas : Measurable[Z] μ[X | Z] := stronglyMeasurable_condExp.measurable
  have hflat : ∀ e' ∈ E, μ[X | Z] e' = μ[X | Z] e := fun _ h => hmeas.factorsThrough h
  change μ[X | Z] e = (P.posterior C y).mean F
  apply mul_left_cancel₀ ((P.bind C).positive y).ne'
  calc
    _ = μ.real E * μ[X | Z] e := congrArg (· * μ[X | Z] e) hμ.symm
    _ = ∫ x in E, μ[X | Z] x ∂μ := by
      rw [setIntegral_congr_fun (g := fun _ => μ[X | Z] e) (hEZ _ hE) hflat,
        setIntegral_const, smul_eq_mul]
    _ = ∫ x in E, X x ∂μ := setIntegral_condExp hEZ hX hE
    _ = P.mean (fun x => (C x).mass y * F x) := integral_column hc hq s F y
    _ = _ := (P.posterior_mean C y F).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
