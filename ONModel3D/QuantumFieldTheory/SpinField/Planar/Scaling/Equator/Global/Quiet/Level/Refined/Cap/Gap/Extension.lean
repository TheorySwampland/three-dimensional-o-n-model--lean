module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Reflection

/-! The reflected comparison passes to the entire closed linear span
of the initial data. Only the test on the smaller disk is required to
have norm bounded by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open Set Submodule
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X : Set (ℝ → H)} {x y : ℝ → H} {q r : ℝ} {u v a : H}

structure Family (X : Set (ℝ → H)) (q : ℝ) : Prop where
  mild : ∀ x ∈ X, Mild x q
  mirror : ∀ x ∈ X, ∀ y ∈ X, Reflects x y

def initial (X : Set (ℝ → H)) := (Submodule.span ℂ ((fun x : ℝ → H => x 1) '' X)).topologicalClosure

theorem Family.bound (h : Family X q) (hx : x ∈ Submodule.span ℂ X) (hr : r ∈ Ioc (0:ℝ) 1) :
    ‖x r‖ ≤ ‖x 1‖ * r^q := by
  have hm : Mild x q := by
    induction hx using Submodule.span_induction with
    | mem z hz => exact h.mild z hz
    | zero => exact ⟨0,by simp⟩
    | add _ _ _ _ ha hb => exact ha.add hb
    | smul c _ _ ha => exact ha.smul c
  have hu (z) (hz : z ∈ X) : Reflects x z := by
    clear hm
    induction hx using Submodule.span_induction with
    | mem w hw => exact h.mirror w hw z hz
    | zero => simp [Reflects]
    | add i j _ _ ha hb =>
      intro s hs
      simp only [Pi.add_apply,inner_add_left,ha s hs,hb s hs]
    | smul c i _ ha =>
      intro s hs
      simp only [Pi.smul_apply,inner_smul_left,ha s hs]
  refine hm.bound ?_ hr
  suffices ∀ z ∈ Submodule.span ℂ X, Reflects x z from this _ hx
  intro z hz
  induction hz using Submodule.span_induction with
  | mem w hw => exact hu w hw
  | zero => simp [Reflects]
  | add i j _ _ ha hb =>
    intro s hs
    simp only [Pi.add_apply,inner_add_right,ha s hs,hb s hs]
  | smul c i _ ha =>
    intro s hs
    simp only [Pi.smul_apply,inner_smul_right,ha s hs]

theorem Family.test (h : Family X q) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : ∀ x ∈ X, ⟪u,x 1⟫_ℂ = ⟪v,x r⟫_ℂ) (hv : ‖v‖ ≤ 1)
    (ha : a ∈ initial X) : ‖⟪u,a⟫_ℂ‖ ≤ ‖a‖ * r^q := by
  have hh (w : H) (hw : w ∈ Submodule.span ℂ ((fun x : ℝ → H => x 1) '' X)) :
      ∃ x ∈ Submodule.span ℂ X, x 1 = w ∧ ⟪u,w⟫_ℂ = ⟪v,x r⟫_ℂ := by
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y,hy,rfl⟩ := hz
      exact ⟨y,subset_span hy,rfl,hf y hy⟩
    | zero => exact ⟨0,zero_mem _,by simp⟩
    | add i j _ _ hi hj =>
      obtain ⟨x,hx,rfl,he⟩ := hi
      obtain ⟨y,hy,rfl,he'⟩ := hj
      exact ⟨x+y,add_mem hx hy,rfl,by simp only [Pi.add_apply,inner_add_right,he,he']⟩
    | smul c i _ hi =>
      obtain ⟨x,hx,rfl,he⟩ := hi
      exact ⟨c • x,(Submodule.span ℂ X).smul_mem c hx,rfl,by simp only [Pi.smul_apply,inner_smul_right,he]⟩
  refine closure_minimal (s := (Submodule.span ℂ ((fun x : ℝ → H => x 1) '' X) : Set H))
    (t := {w | ‖⟪u,w⟫_ℂ‖ ≤ ‖w‖ * r^q}) ?_
    (isClosed_le (continuous_const.inner continuous_id).norm (continuous_norm.mul continuous_const)) ha
  intro w hw
  obtain ⟨x,hx,rfl,he⟩ := hh w hw
  change ‖⟪u,x 1⟫_ℂ‖ ≤ _
  rw [he]
  exact (norm_inner_le_norm ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (h.bound hx hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
