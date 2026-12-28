module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Weak

/-!
# Exterior prediction of bounded measurable readings

The bounds are imposed almost everywhere under the limiting
magnetic law. The approximants may be chosen separately on the
two sides of the annulus.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical MeasureTheory ProbabilityTheory Filter

variable {μ : FieldLaw 2} {C : ℝ}

def Bounded (μ : FieldLaw 2) (C : ℝ) : Prop :=
  ∀ r s : ℝ, 0 < r → 2*r ≤ s → ∀ (X Y : Field 2 → ℝ) (M N : ℝ),
    Measurable[information (core r)] X → Measurable[information (outside s)] Y →
    (∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ M) → (∀ᵐ ω ∂μ.toMeasure, |Y ω| ≤ N) →
      Pair μ.toMeasure X Y M N (C * Real.sqrt (r / s))

theorem ContinuousBound.bounded (h : ContinuousBound μ C) : Bounded μ C := by
  intro r s hr hs X Y M N hX hY hM hN
  obtain ⟨A,hA,hb,ha⟩ := approximate μ hX hM
  obtain ⟨B,hB,hc,hb'⟩ := approximate μ hY hN
  have hu := Controlled.uniform (u := fun n => ⇑(A n)) (hX.mono (information_le _) le_rfl) hM
    (fun n => (A n).continuous.measurable) hb ha
  have hv := Controlled.uniform (u := fun n => ⇑(B n)) (hY.mono (information_le _) le_rfl) hN
    (fun n => (B n).continuous.measurable) hc hb'
  exact Pair.limit (.of_forall fun n => h r s hr hs (A n) (B n) M N
    (hA n) (hB n) (hb n) (hc n)) (hu.cross hv) hv.second

def Second (μ : FieldLaw 2) (C : ℝ) : Prop :=
  ∀ r s : ℝ, 0 < r → 2*r ≤ s → ∀ (X Y : Field 2 → ℝ) (M : ℝ),
    Measurable[information (core r)] X → Measurable[information (outside s)] Y →
    (∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ M) → MemLp Y 2 μ.toMeasure →
      covariance X Y μ.toMeasure ^ 2 ≤
        C * Real.sqrt (r / s) * M^2 * (∫ ω, Y ω ^ 2 ∂μ.toMeasure)

theorem Bounded.second (h : Bounded μ C) : Second μ C := by
  intro r s hr hs X Y M hX hY hM hy
  let F (n : ℕ) (ω : Field 2) := if |Y ω| ≤ n then Y ω else 0
  have hf (n) : Measurable[information (outside s)] (F n) := by
    let _ : MeasurableSpace (Field 2) := information (outside s)
    exact Measurable.ite (measurableSet_le hY.norm measurable_const) hY measurable_const
  have hb (n ω) : |F n ω| ≤ n := by
    dsimp only [F]
    split
    · assumption
    simp
  have hv : Controlled μ.toMeasure Y (fun ω => |Y ω|) F := by
    refine ⟨hy,hy.norm,fun n => (hf n).mono (information_le _) le_rfl,
      fun n => .of_forall fun ω => ?_,.of_forall fun ω => ?_⟩
    · dsimp only [F]
      split <;> simp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |Y ω|] with n hn
    simp [F,hn]
  have hx := hX.mono (information_le _) le_rfl
  have hu := Controlled.constant (μ := μ.toMeasure)
    (MemLp.of_bound hx.aestronglyMeasurable M (by simpa only [Real.norm_eq_abs] using hM)) hx
  exact le_of_tendsto_of_tendsto ((hu.cross hv).pow 2) (hv.second.const_mul _)
    (.of_forall fun n => (h r s hr hs X (F n) M n hX (hf n) hM (.of_forall (hb n))).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
