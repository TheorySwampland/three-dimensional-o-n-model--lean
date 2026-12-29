module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Visibility

/-! The adjacent-steps estimate is needed only on a fixed dyadic
pair, after thermal prediction in one box and in second moment.
The fourth moment on the starting report is allowed to depend on
where the summable tail starts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Forecast (prediction domain)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)}
    {b : ℕ → Length.Band} {a z : ℕ → Spacing} {F : Entries}
    {r u v : ℕ → ℕ} {e : ℕ → ℝ} {m : ℕ}

def difference (b : Length.Band) (a : Spacing) (j : ℕ) (i t : Fin 3) : ℝ :=
  lpNorm (prediction b a (d.column b a (j+1) i t - d.column b a j i t))
    2 (XY.freeState b).toMeasure

def Series (S : LatticeFamily) (K : Set (FieldLaw 2)) (m : ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ j ≥ m, ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
    Realization S b a z Q → ∀ᶠ k in atTop, ∀ i t, d.difference (b k) (a k) j i t ≤ e j

def Allowed (b : Length.Band) (a z : Spacing) (m : ℕ) (e : ℕ → ℝ) (r : ℕ → ℕ)
    (j : ℕ) : Prop :=
  Matches b a z (d.column b a) r j ∧ d.paid b a j (d.stepPrice j) ∧ m ≤ j ∧
    ∀ n ∈ Finset.Ico m j, ∀ i t, d.difference b a n i t ≤ e n

def selected (m : ℕ) (e : ℕ → ℝ) (r : ℕ → ℕ) (b : Length.Band) (a z : Spacing) :=
  Gaussian.choose a (d.Allowed b a z m e r)

theorem fixed_paid (ha : Vanishing a) :
    ∀ᶠ j in atTop, ∀ᶠ k in atTop, ∀ b, d.paid b (a k) j (d.stepPrice j) := by
  filter_upwards [d.step_inside ha one_pos] with j hj
  filter_upwards [hj,d.step_bound ha j] with k hk ht b
  exact ⟨hk,fun i t =>
    (project_lp b _ (d.step_test b _ j i t).continuous).trans (ht b i t)⟩

theorem allowed {Q : FieldLaw 2} (hQ : Q ∈ K) (h : Realization S b a z Q)
    (he : d.Series S K m e)
    (hr : Anchored b a z (fun k => d.column (b k) (a k)) F r) :
    let u := fun k => d.selected m e r (b k) (a k) (z k)
    (∀ᶠ k in atTop, d.Allowed (b k) (a k) (z k) m e r (u k)) ∧
    Tendsto u atTop atTop := by
  refine choose_good h.fine ?_
  filter_upwards [d.fixed_paid h.fine,eventually_ge_atTop m] with j hj hmj
  have hu : ∀ᶠ k in atTop, ∀ n ∈ Finset.Ico m j,
      ∀ i t, d.difference (b k) (a k) n i t ≤ e n :=
    (eventually_all_finset _).mpr fun n hn => he n (Finset.mem_Ico.mp hn).1 Q hQ b a z h
  filter_upwards [hj,hu,hr.matches_at j] with k hk hk' hk''
  exact ⟨hk'',hk _,hmj,hk'⟩

theorem sample_bound (ha : Vanishing a) (he : Summable e) (he' : ∀ j, 0 ≤ e j)
    (hr : Anchored b a z (fun k => d.column (b k) (a k)) F r)
    (hu : Tendsto u atTop atTop)
    (hv : ∀ᶠ k in atTop, d.Allowed (b k) (a k) (z k) m e r (u k)) :
    Samples b a z (fun k => d.column (b k) (a k) (u k)) F
      (d.stepPrice m + ∑' j, e j) := by
  refine ⟨hr.reads hu (hv.mono fun _ hk => hk.1),
    hv.mono (fun _ hk i t => d.column_test hk.2.1 i t),
    Eventually.of_forall (fun _ => d.column_trace _ _ _),?_⟩
  filter_upwards [hv,d.column_moments ha m] with k hk hm i t
  let W := fun j => d.column (b k) (a k) j i t
  have hw (j) : Continuous (W j) := d.column_continuous _ _ _ _ _
  have hg := telescope_two (b k) (domain (a k)) W hw hk.2.2.1 he he' zero_le_one
    (fun j hj => by rw [one_mul]; exact hk.2.2.2 j hj i t)
  rw [one_mul] at hg
  erw [← square_eq (Contact.project_continuous (b k) (domain (a k)) (hw (u k)))]
  exact pow_le_pow_left₀ lpNorm_nonneg (hg.trans (add_le_add (hm _ i t).1 le_rfl)) 2

theorem approximate (ha : Vanishing a) (he : Summable e) (he' : ∀ j, 0 ≤ e j)
    (hu : Tendsto u atTop atTop)
    (hv : ∀ᶠ k in atTop, d.Allowed (b k) (a k) (z k) m e r (u k))
    (i t : Fin 3) : Approximate b a (fun k => d.column (b k) (a k) (u k) i t) := by
  intro ε hε
  let tail j := (∑' n, e n) - ∑ n ∈ Finset.range j, e n
  have h₀ : Tendsto tail atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' n, e n)).sub he.hasSum.tendsto_sum_nat
  have h₁ := h₀.pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h₁
  obtain ⟨j,hj,hj',hs⟩ := ((eventually_ge_atTop m).and
    ((d.fixed_paid ha).and (h₁.eventually_le_const hε))).exists
  refine ⟨fun k => d.column (b k) (a k) j i t,d.stepPrice j,?_⟩
  filter_upwards [hv,hu.eventually_ge_atTop j,hj',d.column_moments ha j]
    with k hk hu' hp hq
  refine ⟨d.column_test (hp _) i t,(hq _ i t).2,?_⟩
  let W := fun n => d.column (b k) (a k) n i t
  have hw (n) : Continuous (W n) := d.column_continuous _ _ _ _ _
  have hg := telescope_sub_two (b k) (domain (a k)) W hw hu' (u := e) (B := 1)
    (fun n hn => by
      rw [one_mul]
      obtain ⟨h₂,h₃⟩ := Finset.mem_Ico.mp hn
      exact hk.2.2.2 n (Finset.mem_Ico.mpr ⟨hj.trans h₂,h₃⟩) i t)
  rw [one_mul,Finset.sum_Ico_eq_sub e hu'] at hg
  have hl := hg.trans (sub_le_sub (he.sum_le_tsum (Finset.range (u k)) (fun n _ => he' n)) le_rfl)
  rw [prediction,project_sub _ _ (hw (u k)) (hw j)]
  exact (pow_le_pow_left₀ lpNorm_nonneg hl 2).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
