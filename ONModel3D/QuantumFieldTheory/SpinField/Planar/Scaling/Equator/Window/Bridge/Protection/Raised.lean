module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Support

/-! The extra time marks stay on the original word. Thus raising a
loop kernel by a positive exponential preserves the protected set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection

open MeasureTheory NonGaussian
open NonGaussian.Bridge.Chain NonGaussian.Bridge.Chain.Marks
open scoped ENNReal Classical

variable {I : Type} [Fintype I] [DecidableEq I] {B : I → Prop} {v q : I → ℝ}
    {a k : Kernel I} {F G : Reading I}

def Off (B : I → Prop) (a : Kernel I) :=
  ∀ u, a u ≠ 0 → ∀ i ∈ u, ¬ B i

def Clean (B : I → Prop) (q : I → ℝ) :=
  0 ≤ q ∧ q ≤ 1 ∧ ∀ i, B i → q i = 1

omit [Fintype I] in
theorem Off.mono (ha : Off B a) (hq : Clean B q) (h : ∀ r, Clean B r → F r ≤ G r) :
    act a F q ≤ act a G q := by
  refine tsum_le_tsum fun u => ?_
  by_cases hu : a u = 0
  · simp [hu]
  refine mul_le_mul_right (Current.Twist.Row.Aperture.Saving.supported hq.1
    (ha u hu) fun r hr => h r ⟨hr.1,hr.2.1.trans hq.2.1,fun i hi => ?_⟩) _
  exact (hr.2.2 _ (not_not.mpr hi)).trans (hq.2.2 i hi)

theorem Off.attach (ha : Off B a) (w : I → ℝ≥0∞) : Off B (Marks.attach w a) := by
  intro u h
  cases u with
  | nil => simp
  | cons i u =>
    have ht : Marks.attach w a (i::u) = w i * (a u * (u.count i : ℝ≥0∞)) := by
      simp [Marks.attach,atSite,visits]
    rw [ht] at h
    have hc := right_ne_zero_of_mul h
    have hu : i ∈ u := by
      by_contra hn
      exact hc (by simp [List.count_eq_zero_of_not_mem hn])
    have he := ha u (left_ne_zero_of_mul hc)
    exact List.forall_mem_cons.mpr ⟨he _ hu,he⟩

def augmented (v : I → ℝ) (a : Kernel I) (n : ℕ) :=
  assigned (fun _ : ℕ => fun i => ENNReal.ofReal (v i)) (Finset.range n) a

def raised (v : I → ℝ) (a : Kernel I) : Kernel I := fun u =>
  ∑' n, (n.factorial : ℝ≥0∞)⁻¹ * augmented v a n u

theorem Off.raised (ha : Off B a) (v : I → ℝ) : Off B (Protection.raised v a) := by
  have hh (l : List ℕ) : Off B (l.foldr
      (fun _ => Marks.attach fun i => ENNReal.ofReal (v i)) a) := by
    induction l with
    | nil => exact ha
    | cons _ l ih => exact ih.attach _
  intro u hu i hi h
  exact hu (tsum_eq_zero_iff.mpr fun n =>
    mul_eq_zero_of_right _ (Classical.byContradiction fun hn =>
      hh (Finset.range n).toList u hn i hi h))

theorem augmented_eq (v : I → ℝ) (a : Kernel I) (n : ℕ) (hf : Measurable F) (q : I → ℝ) :
    act (augmented v a n) F q =
      act a (fun r => lag (fun i => ENNReal.ofReal (v i)) q r ^ n * F r) q := by
  rw [augmented,assigned_eq _ _ _ hf]
  simp only [price,Finset.prod_const,Finset.card_range]

theorem raised_eq (hv : 0 ≤ v) (a : Kernel I) (hf : Measurable F) (hq : 0 ≤ q) :
    act (raised v a) (tilt v F) q = tilt v (act a F) q := by
  let w := fun i => ENNReal.ofReal (v i)
  let G (n : ℕ) (r : I → ℝ) := lag w q r ^ n * tilt v F r
  have hg (n) : Measurable (G n) :=
    ((measurable_lag w q).pow_const n).mul (measurable_tilt v hf)
  have he (n : ℕ) : act (augmented v a n) (tilt v F) q = act a (G n) q :=
    augmented_eq v a n (measurable_tilt v hf) q
  have ha : act (raised v a) (tilt v F) q =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * act (augmented v a n) (tilt v F) q := by
    simp only [act,raised,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right,mul_assoc]
    exact tsum_comm
  rw [ha]
  simp only [he,← act_scale a (hg _)]
  rw [← act_series a (f := fun n r => (n.factorial : ℝ≥0∞)⁻¹ * G n r)
    (fun n => (hg n).const_mul _)]
  change _ = ENNReal.ofReal (Real.exp (amount v q)) * act a F q
  rw [← act_scale a hf]
  exact Marks.congr a hq fun _ _ hr => (lag_series hv hr F).symm

theorem interchange (hv : 0 ≤ v) (a k : Kernel I) (hf : Measurable F) (hq : 0 ≤ q) :
    act k (tilt v (act a F)) q = act (raised v a) (act k (tilt v F)) q := by
  rw [act_comm _ _ (measurable_tilt v hf)]
  exact Marks.congr k hq fun _ hr _ => (raised_eq hv a hf hr).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection
end
