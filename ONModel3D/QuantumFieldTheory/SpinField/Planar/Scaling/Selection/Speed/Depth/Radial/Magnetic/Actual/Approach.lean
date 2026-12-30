module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row
import Mathlib.Tactic.Positivity

/-! Coefficient limits and uniform first derivatives for the actual
word laws suffice for the common moving equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row

open Filter Reference Meet Meet.Posterior Meet.Coupling Meet.Trajectory Meet.Resolvent Layer.Word
open scoped Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Reading.Tests A E}
    {l : Filter ℕ} {n : ℕ → ℕ} {R : ℕ → ℤ → Row B X} {r : Row B X}

/-- The coefficient bounds are measured in the dual norm. Only
degree one requires uniform convergence on the full window. -/
structure Follows (l : Filter ℕ) (n : ℕ → ℕ) (R : ℕ → ℤ → Row B X) (r : Row B X) :
    Prop where
  growth : Growth l (fun s i => (R s i).terms)
  limit : ∀ i k v, Tendsto (fun s => (R s i).terms (k+1) v) l (𝓝 (r.terms (k+1) v))
  linear : ∃ δ : ℕ → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
    ‖first r.terms - first (R s i).terms‖ ≤ δ s

theorem map_growth {t : ℕ → ℤ → FormalMultilinearSeries ℝ X E} (L : E →L[ℝ] F)
    (h : Growth l t) : Growth l (fun s i => L.compFormalMultilinearSeries (t s i)) := by
  intro k
  refine ((Mild.const l ‖L‖).mul (h k).norm).mono (.of_forall fun s i => ?_)
  exact L.norm_compContinuousMultilinearMap_le (t s i k)

theorem project_growth {t : ℕ → ℤ → FormalMultilinearSeries ℝ X F} (m : F →L[ℝ] ℝ)
    (h : Growth l t) : Growth l (fun s i => project m (t s i)) :=
  map_growth (StrongDual.smulRightL ℝ F F m) h

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    {z : ℕ → ℤ → Letters A} (Q : Reading.Sample B q)
    (Z₀ : ∀ s i, Reading.Sample B (z s i)) (D : Detector A X)

theorem Follows.laws (h : Follows l n R r)
    (he : Mild l (fun s i => ‖(Z₀ s i).embed‖)) :
    Growth l (fun s i => (R s i).law (Z₀ s i).law) := by
  intro k
  cases k with
  | zero =>
    refine he.mono (.of_forall fun s i => ?_)
    have hh := ContinuousMultilinearMap.curry0_norm ((R s i).law (Z₀ s i).law 0)
    rw [← hh]
    change ‖(R s i).law (Z₀ s i).law 0 _‖ ≤ _
    rw [law_zero]
    exact (Z₀ s i).norm_law
  | succ k =>
    simp only [law_succ]
    exact h.growth (k+1)

theorem Follows.local_limit (h : Follows l n R r) :
    Kernel.Local l (base Z₀ R D) (r.forward D) (r.posterior Q.law) Q.law := by
  constructor
  · intro i k v
    exact ((B.cylinders.operator D).continuous.tendsto _).comp (h.limit i (k+1) v)
  · intro i k v
    simp only [base,Reading.laws,posterior_apply,Reading.Sample.law_one,one_smul,law_succ]
    exact h.limit i (k+1) v
  intro i k v d
  simp only [base,posterior_apply,law_succ]
  exact (h.limit i k v).const_smul _

theorem Follows.approach (h : Follows l n R r)
    (he : Mild l (fun s i => ‖(Z₀ s i).embed‖)) :
    Approach l n (base Z₀ R D) Z₀ (r.forward D) (r.posterior Q.law) Q Q.law := by
  refine ⟨rfl,?_,?_,he,map_growth (B.cylinders.operator D) h.growth,
    project_growth B.mass (h.laws Z₀ he),h.local_limit Q Z₀ D,?_⟩
  · intro s i d
    rw [base,baseline_apply,_root_.smul_apply,(Z₀ s i).law_one,smul_eq_mul,mul_one]
  · intro s i k v d
    rw [base,posterior_apply,law_succ,_root_.smul_apply,(R s i).unit,smul_zero]
  obtain ⟨δ,hδ,hb⟩ := h.linear
  let C := B.cylinders.operator D
  refine ⟨fun s => (‖C‖+1)*δ s,by simpa only [mul_zero] using hδ.const_mul (‖C‖+1),?_⟩
  filter_upwards [hb] with s hs
  refine ⟨mul_nonneg (by positivity) hs.1,fun i hi => ?_⟩
  simp only [base,Reading.laws,restricted_zero _ _ Q.law_one,sub_zero,norm_zero,zero_add,
    feedback_eq _ _ Q.law_one,feedback_eq _ _ (Z₀ s (i+1)).law_one,forward_first]
  rw [← ContinuousLinearMap.comp_sub,add_mul,one_mul]
  exact add_le_add ((C.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (hs.2 i hi) (norm_nonneg _))) (hs.2 i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row
end
