module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Approximation

/-!
# Two regions of magnetic information

Prove the correlation estimate first for bounded continuous readings.
Independent bounded approximation on each side and simultaneous
truncation then give the same estimate for arbitrary local L² readings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical MeasureTheory Filter QFTInfra.Foundation
open scoped BoundedContinuousFunction

variable {μ : FieldLaw 2} {U V : Set (Point 2)} {C : ℝ}

def Separated (μ : FieldLaw 2) (U V : Set (Point 2)) (C : ℝ) : Prop :=
  ∀ X Y : Field 2 → ℝ, Measurable[information U] X → Measurable[information V] Y →
    MemLp X 2 μ.toMeasure → MemLp Y 2 μ.toMeasure → Cross μ.toMeasure X Y C

theorem Separated.swap (h : Separated μ U V C) : Separated μ V U C :=
  fun X Y hx hy hX hY => (h Y X hy hx hY hX).swap

theorem Separated.mono (h : Separated μ U V C) {U' V' : Set (Point 2)} {D : ℝ}
    (hu : U' ⊆ U) (hv : V' ⊆ V) (hc : C ≤ D) : Separated μ U' V' D :=
  fun X Y hx hy hX hY => (h X Y (hx.mono (information_mono hu) le_rfl)
    (hy.mono (information_mono hv) le_rfl) hX hY).mono hc

private theorem truncate {X : Field 2 → ℝ} (hX : Measurable[information U] X)
    (hx : MemLp X 2 μ.toMeasure) :
    ∃ F : ℕ → Field 2 → ℝ, Controlled μ.toMeasure X (fun ω => |X ω|) F ∧
      (∀ n, Measurable[information U] (F n)) ∧ (∀ n ω, |F n ω| ≤ n) := by
  let F (n : ℕ) (ω : Field 2) := if |X ω| ≤ n then X ω else 0
  have hf (n) : Measurable[information U] (F n) := by
    let _ : MeasurableSpace (Field 2) := information U
    exact Measurable.ite (measurableSet_le hX.norm measurable_const) hX measurable_const
  refine ⟨F,⟨hx,hx.norm,fun n => (hf n).mono (information_le _) le_rfl,
    fun n => .of_forall fun ω => ?_,.of_forall fun ω => ?_⟩,hf,?_⟩
  · dsimp only [F]
    split <;> simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |X ω|] with n hn
    simp [F,hn]
  intro n ω
  dsimp only [F]
  split
  · assumption
  simp

theorem Separated.of_continuous
    (h : ∀ X Y : Field 2 →ᵇ ℝ, Measurable[information U] X → Measurable[information V] Y →
      Cross μ.toMeasure X Y C) :
    Separated μ U V C := by
  intro X Y hX hY hx hy
  obtain ⟨F,hf,hF,hF'⟩ := truncate hX hx
  obtain ⟨G,hg,hG,hG'⟩ := truncate hY hy
  refine Cross.dominated hf hg fun n => ?_
  obtain ⟨A,hA,hb,ha⟩ := approximate μ (hF n) (.of_forall (hF' n))
  obtain ⟨B,hB,hc,hb'⟩ := approximate μ (hG n) (.of_forall (hG' n))
  have hu := Controlled.uniform (u := fun i => ⇑(A i)) (hf.measurable n) (.of_forall (hF' n))
    (fun i => (A i).continuous.measurable) hb ha
  have hv := Controlled.uniform (u := fun i => ⇑(B i)) (hg.measurable n) (.of_forall (hG' n))
    (fun i => (B i).continuous.measurable) hc hb'
  exact Cross.dominated hu hv fun i => h (A i) (B i) (hA i) (hB i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
