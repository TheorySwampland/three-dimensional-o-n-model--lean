module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Secant

/-! The pulse comparison is used before averaging over shoulders. It
provides the same growing family of secants as in the angular argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

open Window (arm arm_tendsto)
open Window.Pulse (Lattice exponent exponent_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {F : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {B K H E : ℝ}
  {f : ℕ → FieldLaw 2 → ℝ}

/-- Compare one genuine arm to the strip at the same lattice spacing. -/
def sample (F : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℕ) (a : Spacing) : ℝ :=
  F (arm n) (-Real.log a.val) - X (-Real.log a.val)

theorem sample_spacing (n : ℕ) (t : ℝ) :
    sample F X n (spacing t) = F (arm n) t - X t := by
  simp only [sample, spacing, Real.log_exp, neg_neg]

private theorem times : Tendsto (fun a : Spacing => -Real.log a.val) atBot atTop := by
  refine tendsto_atTop.mpr fun b => (eventually_le_atBot (spacing b)).mono fun a ha => ?_
  have hh := neg_le_neg ((Real.log_le_iff_le_exp a.property).mpr (show a.val ≤ Real.exp (-b) from ha))
  simpa only [neg_neg] using hh

/-- The physical identification needed at each fixed arm. No time
regularity of either raw observation is required. -/
def ArmLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (F : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (f : ℕ → FieldLaw 2 → ℝ) : Prop :=
  ∀ (a : ℕ → Spacing) (P : FieldLaw 2), Vanishing a →
    Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 P) →
      ∀ n, Tendsto (sample F X n ∘ a) atTop (𝓝 (f n P))

/-- Both the power loss and the order of continuum secants follow from
the lattice pulse assumptions used for the global angular comparison. -/
theorem ArmLimit.secant (hf : ArmLimit ν S p F X f) (hl : Lattice F X B K H E)
    (hK : 0 ≤ K) (hH : 0 < H) (hE : 0 < E) :
    ∃ T : Secant ν S p (deficit f), T.field = f ∧ T.lattice = sample F X := by
  obtain ⟨A, _, ha⟩ := hl.lower hK hH hE
  have hsmall : Tendsto (fun n => A * arm n ^ exponent) atTop (𝓝 0) := by
    have h := ((arm_tendsto.mono_right nhdsWithin_le_nhds).rpow_const
      (Or.inr exponent_pos.le)).const_mul A
    simpa only [Real.zero_rpow exponent_pos.ne', mul_zero] using h
  have hlow (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ a in atBot, -(A * arm n ^ exponent) - ε ≤ sample F X n a :=
    times.eventually (ha (arm n) (Real.exp_pos _) _ (sub_lt_self _ hε))
  have ho (P : FieldLaw 2) (hP : P ∈ clusterLaws ν S p) :
      Monotone (fun n => f n P) := by
    obtain ⟨a, hvan, hlim⟩ := hP
    intro i j hij
    apply le_of_tendsto_of_tendsto (hf a P hvan hlim i) (hf a P hvan hlim j)
    filter_upwards [(Selection.Speed.tendsto_neg_log hvan).eventually hl.order] with k hk
    have hj : arm j ≤ arm i := Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hij))
    exact sub_le_sub (hk.secant (Real.exp_pos _) (Real.exp_pos _) hj) le_rfl
  exact ⟨⟨sample F X, f, _, hsmall, hlow, hf, ho, fun _ _ => rfl⟩, rfl, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
