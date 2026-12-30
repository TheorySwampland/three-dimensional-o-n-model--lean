module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint

/-! The joint and output laws of a positive channel on arbitrary incoming letters. Composing channels multiplies the single-site transition matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Readout (Reads Separated expect)
open scoped Classical
open Meet.Reading (event measurable_event)
open scoped ProbabilityTheory

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (K : A → Law B) (p : Letters A)

def kernelSensor : Reference.Sensor (Site → A) B where
  read x i := K (x i)
  measurable i b := (measurable_of_finite (fun x => (K x).mass b)).comp (measurable_pi_apply i)

def merge (xy : (Site → A) × (Site → B)) (i : Site) : A × B := (xy.1 i,xy.2 i)

def pairLaw : Letters (A × B) :=
  let μ : ProbabilityMeasure ((Site → A) × (Site → B)) :=
    ⟨Carrier.Spin.joint (kernelSensor K) p,inferInstance⟩
  μ.map merge

theorem pair_entries (S : Finset Site) (z : Pattern (A × B) S) :
    entries (pairLaw K p) S z = together p K S z := by
  let x := Prod.fst ∘ z
  let y := Prod.snd ∘ z
  let D := event S x
  let T := event S y
  let U := kernelSensor K
  let a := ∏ i, (K (x i)).mass (y i)
  have hm : Measurable (merge (A := A) (B := B)) := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have he : merge ⁻¹' event S z = D ×ˢ T := by
    ext w
    change (fun i : ↥S => (w.1 i.val,w.2 i.val)) = z ↔ S.restrict w.1 = x ∧ S.restrict w.2 = y
    exact ⟨fun h => ⟨congrArg (Prod.fst ∘ ·) h,congrArg (Prod.snd ∘ ·) h⟩,
      fun h => funext fun i => Prod.ext (congrFun h.1 i) (congrFun h.2 i)⟩
  have hc : (∫⁻ w in D, Carrier.Spin.letter U w T ∂p.toMeasure) =
      ENNReal.ofReal a * p.toMeasure D := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun (measurable_event _ _) fun w hw => ?_
    change S.restrict w = x at hw
    change U.given w (cylinder S {y}) = _
    rw [U.given_cylinder]
    exact congrArg ENNReal.ofReal (prod_congr rfl fun i _ =>
      congrArg (fun u => (K u).mass (y i)) (congrFun hw i))
  have ha : 0 ≤ a := prod_nonneg fun _ _ => (Law.positive ..).le
  change ((p.toMeasure ⊗ₘ Carrier.Spin.letter U).map merge).real (event S z) =
    p.toMeasure.real D * a
  rw [map_measureReal_apply hm (measurable_event _ _),he,measureReal_def,
    Measure.compProd_apply_prod (measurable_event _ _) (measurable_event _ _),hc,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,mul_comm]
  rfl

theorem linked : Link K p (pairLaw K p) ((kernelSensor K).draw p) := by
  refine ⟨funext fun S => funext (pair_entries K p S),?_⟩
  funext S y
  rw [Reference.Sensor.draw_entries]
  exact Meet.Bulk.cylinder (V := S) p (fun x => ∏ i, (K (x i)).mass (y i))

omit [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
theorem compose_table {q : Letters B} {z : Letters (A × B)} (h : Link K p z q)
    (L : B → Law C) : outputTable q L = outputTable p (fun x => (K x).bind L) := by
  funext S y
  rw [outputTable,h.output,outputTable]
  simp only [outputTable,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc,← mul_sum]
  refine congrArg (entries p S x * ·) ?_
  change _ = ∏ i, ∑ b, (K (x i)).mass b * (L b).mass (y i)
  rw [prod_univ_sum,Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_mul_distrib.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
