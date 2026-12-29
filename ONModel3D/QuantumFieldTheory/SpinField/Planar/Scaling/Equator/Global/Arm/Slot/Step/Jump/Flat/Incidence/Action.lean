module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Reading

/-! Compare four finite chambers with a common exhaustion. The extra
lower base cost cancels between the two endpoint profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {b T H m A B p q : ℝ}
    {f : ℝ → ℝ → ℝ} {mark : ℂ → ℝ} {z : ℂ}

variable {g : ℝ → ℝ}

private theorem base_integrable (hb : SiteBound S b) (T m A B : ℝ) :
    IntegrableOn (fun s => ∫ y in Ioo (-T) 0, pBase S T m s y) (Ioo A B) := by
  have hi : IntegrableOn (fun s => ∫ y in Ioo (-T) 0, pNeg S T 0 m s (fun _ => 0) y)
      (Ioo A B) := (Advance.rectangle hb measurable_const T 0 m A B).integral_prod_left
  have hu : U 0 (fun _ => 0) = ∅ := by
    ext z
    exact iff_of_false (fun h => h.1.not_ge h.2.1.le) (notMem_empty _)
  simpa only [pNeg,J,hu,union_empty,pBase] using hi

theorem W_eq (hb : SiteBound S b) (hg : Measurable g) (T H m A B : ℝ) :
    W S T H m A B g =
      (∫ s in Ioo A B, ∫ y in Ioo (-T) 0, pBase S T m s y) -
      ∫ s in Ioo A B, ∫ y in Ioo (-T) 0, pNeg S T H m s g y := by
  have hi : IntegrableOn (fun s => ∫ y in Ioo (-T) 0, pNeg S T H m s g y) (Ioo A B) :=
    (Advance.rectangle hb hg T H m A B).integral_prod_left
  rw [W,← integral_sub (base_integrable hb T m A B) hi]
  apply integral_congr_ae
  filter_upwards with s
  exact integral_sub (integrable_pBase hb T m s (-T) 0)
    (integrable_pNeg hb T H m s hg (-T) 0)

theorem integrable_F (hb : SiteBound S b) (hg : Measurable g) (T H m A B : ℝ) :
    IntegrableOn (fun s => F S T H m s g) (Ioo A B) := by
  have hi : IntegrableOn (fun s => ∫ y in Ioo (-T) 0, pNeg S T H m s g y) (Ioo A B) :=
    (Advance.rectangle hb hg T H m A B).integral_prod_left
  refine ((base_integrable hb T m A B).sub hi).congr ?_
  filter_upwards with s
  exact (integral_sub (integrable_pBase hb T m s (-T) 0)
    (integrable_pNeg hb T H m s hg (-T) 0)).symm

theorem action (hs : StripEntropy S b) (hT : 0 < T) (hH : 0 < H)
    (hAB : A ≤ B) (h : Path H p q f mark) (m : ℝ) :
    W S T H m A B (f q) - W S T H m A B (f p) =
      ∫ z in region H p q f, (inside S (J T H m A (f (mark z))) z -
        inside S (J T H m B (f (mark z))) z) := by
  have a := (h.upper hs hT hH m A).sub (h.upper hs hT hH m B)
  have d := (Advance.lower_limit hs hT hH hAB h.first.1 m).sub
    (Advance.lower_limit hs hT hH hAB h.last.1 m)
  have e := tendsto_nhds_unique (d.congr (f₂ := fun n =>
      (average S (J T H m A (f q) ∩ Flux.exhaust (T+H) n) -
        average S (J T H m A (f p) ∩ Flux.exhaust (T+H) n)) -
      (average S (J T H m B (f q) ∩ Flux.exhaust (T+H) n) -
        average S (J T H m B (f p) ∩ Flux.exhaust (T+H) n))) (fun _ => by ring)) a
  rw [W_eq hs.site h.last.1,W_eq hs.site h.first.1,
    integral_sub (h.integrable_upper hs.site T m A) (h.integrable_upper hs.site T m B),
    ← e,Advance.slice hs.site h.first.1,Advance.slice hs.site h.last.1]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
