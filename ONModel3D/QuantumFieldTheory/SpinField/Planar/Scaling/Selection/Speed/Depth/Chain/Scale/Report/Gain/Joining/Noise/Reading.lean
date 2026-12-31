module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each scalar recovery has an integrable conditional error bound.
They can therefore be added before any private randomness is drawn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise

open Critical MeasureTheory Filter Reference
open UniqueCFT.Report (Law)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {h : ℝ} {n : ℕ}

open QFTInfra.Foundation (Point)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {U : ℕ → Sensor (Field 2) A} {f g : SpinTest 2}

def Reading (μ : FieldLaw 2) (U : ℕ → Sensor (Field 2) A) (f : SpinTest 2)
    (V : Set (Point 2)) : Prop :=
  ∃ (S : ℕ → Finset Site) (g : ℕ → (Site → A) → ℝ) (B : ℕ → Field 2 → ℝ),
    (∀ n, DependsOn (g n) (S n : Set Site)) ∧
    (∀ n ω, MemLp (g n) 2 ((U n).given ω)) ∧
    (∀ᶠ n in atTop, (∀ i ∈ S n, Division.center n i ∈ V) ∧ Integrable (B n) μ.toMeasure ∧
      ∀ ω : Field 2, (∫ y, (g n y - ω f)^2 ∂(U n).given ω) ≤ B n ω) ∧
    Tendsto (fun n => ∫ ω, B n ω ∂μ.toMeasure) atTop (𝓝 0)

variable {V : Set (Point 2)}

omit [MeasurableSingletonClass A] in
theorem Reading.add (a : Reading μ U f V) (b : Reading μ U g V) :
    Reading μ U (f+g) V := by
  obtain ⟨S,F,B,hS,hF,hB,hl⟩ := a
  obtain ⟨T,G,C,hT,hG,hC,hr⟩ := b
  refine ⟨fun n => S n ∪ T n,fun n y => F n y + G n y,fun n ω => 2*(B n ω + C n ω),
    fun n _ _ h => congrArg₂ (· + ·)
      (hS n fun _ hi => h _ (Finset.mem_union_left _ hi))
      (hT n fun _ hi => h _ (Finset.mem_union_right _ hi)),
    fun n ω => (hF n ω).add (hG n ω),?_,?_⟩
  · filter_upwards [hB,hC] with n hb hc
    refine ⟨fun i hi => (Finset.mem_union.mp hi).elim (hb.1 i) (hc.1 i),
      (hb.2.1.add hc.2.1).const_mul _,fun ω => ?_⟩
    have hi := ((hF n ω).sub (memLp_const (ω f))).integrable_sq
    have hj := ((hG n ω).sub (memLp_const (ω g))).integrable_sq
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      ((hi.add hj).const_mul 2) (.of_forall fun y => ?_)).trans ?_
    · simp only [Pi.add_apply,Pi.sub_apply,map_add]
      linarith only [sq_nonneg ((F n y-ω f)-(G n y-ω g))]
    rw [integral_const_mul,integral_add' hi hj]
    exact mul_le_mul_of_nonneg_left (add_le_add (hb.2.2 ω) (hc.2.2 ω)) zero_le_two
  have ht := (hl.add hr).const_mul 2
  rw [add_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hB,hC] with n hb hc
  rw [integral_const_mul,integral_add hb.2.1 hc.2.1]

omit [MeasurableSingletonClass A] in
theorem Reading.restore (a : Reading μ U f (tsupport ⇑f)) :
    ∃ S : ℕ → Finset Site, ∃ g : ℕ → (Site → A) → ℝ,
      (∀ n, DependsOn (g n) (S n : Set Site)) ∧
      (∀ᶠ n in atTop, ∀ i ∈ S n, Division.center n i ∈ tsupport ⇑f) ∧
      Tendsto (fun n => ∫ ω, ∫ y, (g n y - ω f)^2 ∂(U n).given ω ∂μ.toMeasure) atTop (𝓝 0) := by
  obtain ⟨S,g,B,hs,_,hb,ht⟩ := a
  refine ⟨S,g,hs,hb.mono fun _ h => h.1,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (.of_forall fun _ => integral_nonneg fun _ =>
      integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [hb] with n h
  exact integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    h.2.1 (.of_forall h.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise
