module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Visit
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-! A canonical joint probability space for an initial array and a
terminal array. At a fixed input the terminal letters are independent
and each terminal block reads its own initial cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory ProbabilityTheory
open UniqueCFT.Observation (finiteLaw finiteLaw_probability)
open UniqueCFT.Report (Law)
open Letter (Word)
open scoped ProbabilityTheory

variable {A H : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N : ℕ} (K : Site → Word H r → Law A)

def coin (i : Site) (w : Word H r) := finiteLaw (K i w).mass

instance probability_coin (i : Site) (w : Word H r) : IsProbabilityMeasure (coin K i w) :=
  finiteLaw_probability (fun a => ((K i w).positive a).le) (K i w).total

def letters (x : Site → H) (i : Site) : Word H r := fun d => x (child r i d)

def distribute (x : Site → H) : Measure (Site → A) :=
  Measure.infinitePi fun i => coin K i (letters x i)

instance distribute_probability (x : Site → H) : IsProbabilityMeasure (distribute K x) := by
  unfold distribute
  infer_instance

theorem distribute_word (x : Site → H) (v : Word A N) :
    distribute K x (window (box N) ⁻¹' {v}) =
      ENNReal.ofReal ((transition (N := N) K (window (box (combine N r)) x)).mass v) := by
  classical
  change Measure.infinitePi (fun i => coin K i (letters x i)) (cylinder (α := fun _ : Site => A) (box N) {v}) = _
  rw [Measure.infinitePi_cylinder (X := fun _ : Site => A) (s := box N) _ (measurableSet_singleton v),Measure.pi_singleton]
  have he (i : ↥(box N)) :
      coin K i.val (letters x i.val) {v i} =
        ENNReal.ofReal ((K i.val (letters x i.val)).mass (v i)) := by
    simp [coin,finiteLaw,Set.indicator]
  simp_rw [he]
  exact (ENNReal.ofReal_prod_of_nonneg (fun (i : ↥(box N)) _ =>
    ((K i.val (letters x i.val)).positive (v i)).le)).symm

variable [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]

omit [MeasurableSingletonClass A] in
theorem measurable_distribute : Measurable (distribute K) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => Measurable fun x => distribute K x s)
    (s := measurableCylinders (fun _ : Site => A)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) ?_ ?_ ?_
  · intro s hs
    obtain ⟨D,U,hU,rfl⟩ := (mem_measurableCylinders _).mp hs
    simp only [distribute,Measure.infinitePi_cylinder (X := fun _ : Site => A) (s := D) _ hU]
    let f (w : ↥D → Word H r) := Measure.pi (fun i : ↥D => coin K i.val (w i)) U
    exact (measurable_of_finite f).comp (show Measurable
      (fun (x : Site → H) (i : ↥D) => letters (r := r) x i.val) from
        Measurable.of_eval fun i => Measurable.of_eval fun d => measurable_pi_apply (child r i.val d))
  · intro t ht h
    simpa only [measure_compl ht (measure_ne_top _ _),measure_univ] using
      Measurable.const_sub h (1 : ENNReal)
  · intro s hd hs h
    simpa only [measure_iUnion hd hs] using Measurable.tsum h

def channel : Kernel (Site → H) (Site → A) := ⟨distribute K,measurable_distribute K⟩

instance channel_markov : IsMarkovKernel (channel K) := ⟨distribute_probability K⟩

variable (q : Measure (Site → H)) [IsProbabilityMeasure q]

def pair := q ⊗ₘ channel K

instance pair_probability : IsProbabilityMeasure (pair K q) := by
  unfold pair
  infer_instance

omit [MeasurableSingletonClass A] in
theorem first_mass (w : Word H N) :
    (pair K q).real {e | word N Prod.fst e = w} =
      q.real {x | window (box N) x = w} := by
  have he : (pair K q).map Prod.fst = q := Measure.fst_compProd q (channel K)
  change (pair K q).real (Prod.fst ⁻¹' (window (box N) ⁻¹' {w})) = _
  rw [← map_measureReal_apply measurable_fst
    ((measurable_window (A := H) (box N)) (measurableSet_singleton w)),he]
  rfl

theorem linked_pair : Linked (pair K q) Prod.fst Prod.snd K := by
  intro N w v
  let D := (window (box (combine N r))) ⁻¹' {w}
  let S := (window (box N)) ⁻¹' {v}
  have hD : MeasurableSet D := measurable_window _ (measurableSet_singleton w)
  have hS : MeasurableSet S := measurable_window _ (measurableSet_singleton v)
  have hc : (∫⁻ x in D, channel K x S ∂q) =
      ENNReal.ofReal ((transition K w).mass v) * q D := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun hD fun x hx => ?_
    exact (distribute_word K x v).trans (congrArg
      (fun y => ENNReal.ofReal ((transition K y).mass v)) hx)
  rw [first_mass]
  change (q ⊗ₘ channel K).real (D ×ˢ S) = q.real D * _
  rw [measureReal_def,Measure.compProd_apply_prod hD hS,hc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ((transition K w).positive v).le,mul_comm]
  rfl

theorem pair_visits {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {δ : ℝ}
    (h : Visits ν q id K n δ) : Visits ν (pair K q) Prod.fst K n δ := by
  intro N hn
  obtain ⟨c,L,Q,hq,hs⟩ := h N hn
  refine ⟨c,L,Q,fun w => ?_,hs⟩
  rw [first_mass]
  exact hq w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
