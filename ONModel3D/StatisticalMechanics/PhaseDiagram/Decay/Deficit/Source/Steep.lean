module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Face

/-! The cone of the transfer and the translations for the coordinate normals and for the
normals of the planes through one axis and a face diagonal, ward/flux/cone.md (1) and
positive/highpass.md (2), as an operator bound: a difference of one lattice step in any
direction after `l + 2` steps along the normal has norm at most `144 / (l + 1)`. The
diagonal frame is compared with a coordinate frame by the moments of a square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Ratio.Trace.Shift

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n m o : Normal}
  {F G : SpinConfiguration N → ℝ} {c d : Shifts} {β γ : ℝ}

/-- The six steps to a nearest site. -/
def IsStep (a : Site) : Prop := ∃ (i : Fin 3) (s : ℤ), (s = 1 ∨ s = -1) ∧ a = Pi.single i s

/-- The cone of a normal in operator form. -/
def Steep (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) : Prop :=
  ∀ a, IsStep a → IsStep (turn n a) ∧
    ∀ l : ℕ, IsBound ν n ((tau a - 1) * tau n.v ^ (l + 2)) (144 / (l + 1))

/-- The moments of a bounded combination times a step along the normal. -/
theorem moments (hr : IsReflectionPositiveState ν.toMeasure) (hb : IsBound ν n c β) (hβ : 0 ≤ β)
    (hF : Continuous F) {S : Finset Site} (hS : DependsOn F S) (hG : Continuous G)
    {T : Finset Site} (hT : DependsOn G T) :
    ∃ C : ℝ, ∀ᶠ i : ℕ in atTop, ∫ σ, G σ * act ((c * tau n.v) ^ i) F σ ∂ν.toMeasure ≤ C * β ^ i := by
  obtain ⟨a, ha⟩ := exists_above hF hS n
  obtain ⟨b, hb'⟩ := exists_reflect hG hT n
  obtain ⟨M, hM⟩ := (isCompact_range hF.abs).bddAbove
  have hM' (σ) : |F σ| ≤ M := hM ⟨σ, rfl⟩
  refine ⟨size ν n b (fun σ => G (σ ∘ n.mirror b)) * M, ?_⟩
  filter_upwards [eventually_ge_atTop (b - a).toNat] with i hi
  have hs : Above n b (Ratio.Trace.Shift.shift (i • n.v) F) := (ha.shift _).mono (by
    have h2 : i • (2:ℤ) = i * 2 := nsmul_eq_mul _ _
    rw [map_nsmul, n.ht_v, h2]
    omega)
  have hsM : size ν n b (Ratio.Trace.Shift.shift (i • n.v) F) ≤ M := size_le_bound hr hs fun σ => hM' _
  have hH := continuous_act (c ^ i) hs.continuous
  have e2 : ∫ σ, G σ * act ((c * tau n.v) ^ i) F σ ∂ν.toMeasure =
      form ν n b (fun σ => G (σ ∘ n.mirror b)) (act (c ^ i) (Ratio.Trace.Shift.shift (i • n.v) F)) := by
    rw [mul_pow, ← tau_nsmul, act_mul, act_tau]
    exact (integral_preserving (n.mirror_preserving hr b) (hG.mul hH)).symm
  rw [e2]
  refine (le_of_abs_le (form_le hr hb' ((hb.pow hβ i).above hs))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (((hb.pow hβ i).bound hs).trans ?_) size_nonneg
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hsM (pow_nonneg hβ i)

/-- The square of a combination in one frame, read in another frame. -/
theorem transfer (hr : IsReflectionPositiveState ν.toMeasure) (hβ : 0 ≤ β) (hb : IsBound ν n c β)
    {a a' : Shifts} (ha : IsBound ν o a γ) (ha' : IsBound ν o a' γ) (h1 : Adjoint ν o a a')
    (h2 : Adjoint ν o a' a) (he : a' * a = c * tau n.v) : IsBound ν o a √β := by
  refine ⟨ha.above, fun {k F} h => size_le hr (ha.above h)
    (mul_nonneg (Real.sqrt_nonneg _) size_nonneg) ?_⟩
  obtain ⟨S, hS, -⟩ := h.support
  have hG : DependsOn (fun σ => F (σ ∘ o.mirror k)) (S.image (o.mirror k)) := by
    classical
    exact fun σ τ hs => hS fun x hx => hs _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  obtain ⟨C, hC⟩ := moments hr hb hβ h.continuous hS (continuous_mirror h.continuous o k) hG
  have hi := iterate hr (n := o) (B := a' * a) (fun h => by
    rw [act_mul]
    exact ha'.above (ha.above h)) (by
      have := h2.mul h1
      rwa [mul_comm a a'] at this) h (C := C) hβ (hC.mono fun i hi => by
        rw [← he] at hi
        refine le_trans (le_of_eq ?_) hi
        have hH := continuous_act ((a' * a) ^ i) h.continuous
        have := integral_preserving (o.mirror_preserving hr k)
          (F := fun σ => F (σ ∘ o.mirror k) * act ((a' * a) ^ i) F σ)
          ((continuous_mirror h.continuous o k).mul hH)
        rw [← this, form]
        exact integral_congr_ae (.of_forall fun σ => by
          beta_reduce
          rw [comp_mirror]))
  rw [h1 h.continuous (continuous_act _ h.continuous), ← act_mul, mul_pow, Real.sq_sqrt hβ,
    size_sq hr h]
  exact hi

theorem turn_turn (n : Normal) (a : Site) : turn n (turn n a) = a := by
  simp only [turn, map_sub, map_zsmul, n.ht_v, smul_eq_mul]
  module

/-- One step in any direction after `l + 1` steps along a coordinate axis. -/
theorem axis_step (hr : IsReflectionPositiveState ν.toMeasure) (k : Fin 3) {a : Site}
    (ha : IsStep a) (l : ℕ) :
    IsBound ν (.axis k) ((tau a - 1) * tau (Normal.axis k).v ^ (l + 1)) (144 / (l + 1)) := by
  obtain ⟨i, s, hs, rfl⟩ := ha
  have hl : (0:ℝ) < l + 1 := by positivity
  by_cases h : k = i
  · subst h
    have hb (p : ℕ) (hp : l ≤ p) : (1:ℝ) / (2 * p + 1) ≤ 144 / (l + 1) := by
      have : (l:ℝ) ≤ p := by exact_mod_cast hp
      rw [div_le_div_iff₀ (by positivity) hl]
      linarith
    rcases hs with rfl | rfl
    · exact (step hr (.axis k) (l + 1)).mono (hb _ (by omega))
    · have h1 := (step hr (.axis k) l).smul hr (-1)
      rw [abs_neg, abs_one, one_mul] at h1
      have h2 : tau (Pi.single k (-1)) * tau (Normal.axis k).v = 1 := by
        rw [← tau_add, Normal.axis_v, ← Pi.single_add]
        simp [tau_zero]
      have e : (-1:ℝ) • ((tau (Normal.axis k).v - 1) * tau (Normal.axis k).v ^ l) =
          (tau (Pi.single k (-1)) - 1) * tau (Normal.axis k).v ^ (l + 1) := by
        rw [neg_one_smul]
        linear_combination (-tau (Normal.axis k).v ^ l) * h2
      rw [e] at h1
      exact h1.mono (hb _ le_rfl)
  · refine ((oblique_axis h hs).cone hr (l + 1)).1.mono ?_
    push_cast
    exact div_le_div_of_nonneg_left (by norm_num) hl (by linarith)

/-- The coordinate normals. -/
theorem steep_axis (hr : IsReflectionPositiveState ν.toMeasure) (k : Fin 3) :
    Steep ν (.axis k) := by
  intro a ha
  refine ⟨?_, fun l => raise hr (axis_step hr k ha l) (by positivity) (by omega)⟩
  obtain ⟨i, s, hs, rfl⟩ := ha
  by_cases h : k = i
  · subst h
    refine ⟨k, s, hs, ?_⟩
    have h1 : (Pi.single k s : Site) = s • (Normal.axis k).v := by
      rw [Normal.axis_v, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h1, turn, map_zsmul, (Normal.axis k).ht_v]
    simp only [smul_eq_mul]
    module
  · refine ⟨i, -s, by omega, ?_⟩
    have h1 : (Normal.axis k).ht (Pi.single i s) = 0 := (oblique_axis h hs).flat
    rw [turn, h1, zero_smul, zero_sub, Pi.single_neg]

/-- The normals along a face diagonal. -/
theorem steep_diag (hr : IsReflectionPositiveState ν.toMeasure) {k i : Fin 3} (h : k ≠ i) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : Steep ν (.diag k i h s hs) := by
  have ho := oblique_axis h hs
  set o := Normal.diag k i h s hs with hod
  set n := Normal.axis k with hn
  have hv : o.v = Pi.single k 1 + Pi.single i s := ho.sum
  have hi : o.ht (Pi.single i s) = 1 := by
    have h1 := o.ht_v
    rw [hv, map_add, show o.ht (Pi.single k 1) = 1 from ho.lift] at h1
    omega
  have hmove : ∀ a, IsStep a → -1 ≤ o.ht a ∧ IsStep (turn o a) := by
    rintro a ⟨j, t, ht, rfl⟩
    have hz (j : Fin 3) : (Pi.single j t : Site) = t • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    by_cases h1 : j = k
    · subst h1
      have h2 : o.ht (Pi.single j t) = t := by
        rw [hz, map_zsmul, show o.ht (Pi.single j 1) = 1 from ho.lift, smul_eq_mul, mul_one]
      refine ⟨by rw [h2]; omega, i, t * s,
        by rcases ht with rfl | rfl <;> rcases hs with rfl | rfl <;> simp, ?_⟩
      rw [turn, h2, hv, smul_add, ← hz, ← Pi.single_smul, smul_eq_mul]
      abel
    by_cases h2 : j = i
    · subst h2
      have h3 : (Pi.single j t : Site) = (t * s) • Pi.single j s := by
        rw [← Pi.single_smul, smul_eq_mul]
        congr 1
        rcases hs with rfl | rfl <;> ring
      have h4 : o.ht (Pi.single j t) = t * s := by
        rw [h3, map_zsmul, hi, smul_eq_mul, mul_one]
      have h5 : t * s = 1 ∨ t * s = -1 := by
        rcases ht with rfl | rfl <;> rcases hs with rfl | rfl <;> simp
      refine ⟨by rw [h4]; omega, k, t * s, h5, ?_⟩
      rw [turn, h4, hv, smul_add, ← h3, ← Pi.single_smul, smul_eq_mul, mul_one]
      abel
    · have h3 : o.ht (Pi.single j t) = 0 := by
        rw [hod]
        simp [h1, h2]
      refine ⟨by rw [h3]; norm_num, j, -t, by omega, ?_⟩
      rw [turn, h3, zero_smul, zero_sub, Pi.single_neg]
  have hbase : ∀ a, IsStep a → ∀ l : ℕ, IsBound ν o ((tau a - 1) * tau o.v ^ (l + 2)) (1 + 1) := by
    intro a ha l
    have h1 := (hmove a ha).1
    have hv0 : IsBound ν o (tau o.v) 1 := tau_bound hr o
    have h2 : IsBound ν o (tau a * tau o.v) 1 := by
      rw [← tau_add]
      exact .tau hr (by rw [map_add, o.ht_v]; omega)
    have h3 := (h2.sub hr hv0).mul (hv0.pow zero_le_one (l + 1)) (by norm_num)
    rw [one_pow, mul_one] at h3
    convert h3 using 1
    ring
  intro a ha
  have ha' := (hmove a ha).2
  refine ⟨ha', fun l => ?_⟩
  have hu : IsBound ν n (tau n.v * tau (Pi.single i s) ^ (2 * (l + 2))) 1 := by
    have h1 := (tau_bound hr n).mul ((IsBound.tau hr (a := Pi.single i s)
      (show 0 ≤ n.ht _ from ho.flat.ge)).pow zero_le_one (2 * (l + 2))) zero_le_one
    rwa [one_pow, mul_one] at h1
  have h1 := (((axis_step hr k ha l).mul (axis_step hr k ha' l) (by positivity)).mul hu
    (by positivity))
  have ht := adjoint_normal hr o
  have e1 := ((Adjoint.tau hr o a).sub hr .one).mul (ht.pow (l + 2))
  have e2 := ((Adjoint.tau hr o (turn o a)).sub hr .one).mul (ht.pow (l + 2))
  rw [turn_turn] at e2
  have h2 := transfer hr (by positivity) h1 (hbase a ha l) (hbase _ ha' l) e1 e2 (by
    rw [show tau o.v = tau n.v * tau (Pi.single i s) by rw [← tau_add]; exact congrArg tau ho.sum]
    ring)
  rwa [mul_one, Real.sqrt_mul_self (by positivity)] at h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
