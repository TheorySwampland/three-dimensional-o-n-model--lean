module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Sample
import Mathlib.Tactic.Ring

/-! Exact mass of each observed history atom. The only remaining
sum ranges over the unrecorded inner initial word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation

open MeasureTheory ProbabilityTheory
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Sensor Word)
open scoped ProbabilityTheory Classical
local notation "Ω" => SpinConfiguration 2

variable {A H U : Type} [Fintype A] [Fintype H]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {c : Site} {L m n N : ℕ}
    (P : Tree A H c L) (x : Word H m → U) (ν : ProbabilityMeasure Ω)

theorem right_atom (y y' : Word A n) (v : Outside H n N) (σ : Ω) :
    (right P N y σ).real {(y',v)} =
      ({y} : Set (Word A n)).indicator 1 y' * (panel P.history (outer n N) σ).mass v := by
  rw [right,readout,Kernel.map_apply _ (measurable_of_finite _),
    map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  by_cases hy : y' = y
  · subst y'
    have he : (Prod.mk y) ⁻¹' {(y,v)} = {v} := by ext; simp
    rw [he,coins_mass]
    simp
  have he : (Prod.mk y) ⁻¹' {(y',v)} = ∅ := by ext; simp [Ne.symm hy]
  rw [he]
  simp [hy]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace H]
    [MeasurableSingletonClass H] in
theorem glued_weight (hn : n ≤ N) (h : Word H n) (v : Outside H n N) (σ : Ω) :
    (panel P.history (outer n N) σ).mass v * P.history.weight h σ =
      P.history.weight (glue n N h v) σ := by
  simpa only [extract_glue hn,extra_glue] using
    split_weight P.history hn (glue n N h v) σ

theorem atom (hm : m ≤ n) (hn : n ≤ N) (y : Word A n) (u : U)
    (y' : Word A n) (v : Outside H n N) :
    (sample P x N n ν).real {(y,u,y',v)} =
      ({y} : Set (Word A n)).indicator 1 y' *
        ∑ h, P.history.mass ν (glue n N h v) * (P.step h).mass y *
          ({u} : Set U).indicator 1 (x (extract hm h)) := by
  have he := (joint P x N n ν).event y ({u} ×ˢ {(y',v)}) (by measurability)
  rw [show (fun p : Word A n × U × Word A n × Outside H n N =>
    (p.1,p.2.1,p.2.2)) = id from rfl,Measure.map_id,
    Set.singleton_prod_singleton,Set.singleton_prod_singleton] at he
  have hi (h : Word H n) (_ : h ∈ Finset.univ) :
      Integrable (fun σ => P.history.weight (glue n N h v) σ * (P.step h).mass y *
        ({u} : Set U).indicator 1 (x (extract hm h))) ν.toMeasure :=
    (((P.history.weight_test _).integrable _).mul_const _).mul_const _
  rw [he]
  simp_rw [Sensor.mass,← integral_mul_const]
  rw [← integral_finsetSum _ hi,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Kernel.prod_apply,← Set.singleton_prod_singleton,measureReal_prod_prod,right_atom,← mul_assoc,P.left_mass x hm]
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← glued_weight P hn]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation
