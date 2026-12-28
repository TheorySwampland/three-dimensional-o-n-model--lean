module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Source

/-! Keep the same impulse and caps when using a second angular reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

variable {V W : ℕ → ℝ → ℝ → ℝ} {t : ℕ → ℝ} {C : ℝ}

/-- A genuine contact test survives a change of angular table if both
measurements have the same uniform two-radius limit on that column. -/
theorem Contact.change {X : Type*} [TopologicalSpace X] {K : Set X}
    {A : Shoulder} {E : Experiment K} {P : X} {f v : ℝ → ℝ}
    (hc : Contact E A V t P v) (hf : Trace f v C)
    (hv : ∀ k, Measurable (Function.uncurry (V k))) (hr : Reads V t f)
    (hw : ∀ k, Measurable (Function.uncurry (W k))) (hs : Reads W t f) :
    Contact E A W t P v := by
  constructor
  intro T hT n
  obtain ⟨R, hu, hl, he⟩ := hc.test T hT n
  refine ⟨R, hu, hl, ?_⟩
  have hp : Tendsto (fun z : ℝ × ℕ × ℕ => z.2) contacts angles :=
    tendsto_snd.mono_left curry_le_prod
  have h₁ := (A.motion_limit hf hr hv hT n).comp hp
  have h₂ := (A.motion_limit hf hs hw hT n).comp hp
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, sub_self] using (he.add h₁).sub h₂

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ} {P : FieldLaw 2}

theorem Secant.trace (T : Secant ν S p δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : T.Budget) (hP : P ∈ clusterLaws ν S p)
    {c : ℝ} (ht : Tendsto t atTop atTop) (hd : Diagonal V C)
    (hr : Reads V t (profile p δ P c)) :
    Trace (profile p δ P c) (speed (Orbit.timeAct p) δ P) C := by
  refine ⟨hr.bound ht hd, fun s => mul_nonneg Real.pi_pos.le
    (T.nonneg (Orbit.timeAct_mem hν hS hp hP s)), T.interval hν hS hp hb hP, fun s => ?_⟩
  simp only [profile, speed, intervalIntegral.integral_const_mul, intervalIntegral.integral_same,
    mul_zero, add_zero]

/-- Transfer all the inputs, including the same pressure test, to a
different monotone table. Its late diagonal bound is a consequence
of the first potential theorem. -/
def Source.change (H : Source ν S p δ V) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (ho : ∀ i j : ℕ, i ≤ j → ∀ x y, W j x y ≤ W i x y)
    (hm : ∀ k, Measurable (Function.uncurry (W k)))
    (hs : ∀ {t : ℕ → ℝ} {f : ℝ → ℝ}, Tendsto t atTop atTop → Reads V t f → Reads W t f) :
    Source ν S p δ W where
  arm := H.arm
  budget := H.budget
  order := ho
  measurable := hm
  bound := by
    obtain ⟨m, D, hi, hv, _, hb, _⟩ := probe_bounded hν hS hp (H.input hν hS hp)
    have hy := probe_trajectory hν hS hp
    obtain ⟨P, hP⟩ := hy.nonempty
    have hD := (abs_nonneg _).trans (hb P hP)
    have hw : PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
        (Orbit.timeAct p) m W :=
      fun t Q hQ ht hl => hs ht (hv t Q hQ ht hl)
    exact ⟨D + 1, add_nonneg hD zero_le_one, diagonal_of_pair hy hi hw ho hb⟩
  shoulder := H.shoulder
  experiment := H.experiment
  column := by
    intro t P hP ht hl
    obtain ⟨σ, c, hσ, hr, hc⟩ := H.column t P hP ht hl
    obtain ⟨_, _, hd⟩ := H.bound
    have hf := H.arm.trace hν hS hp H.budget hP (ht.comp hσ) hd hr
    have hw := hs (ht.comp hσ) hr
    exact ⟨σ, c, hσ, hw, hc.change hf H.measurable hr hm hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
