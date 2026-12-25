module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Vanish
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Multiply

/-! One bounded insertion between two mirrors, moved by weights without low moments,
positive/highpass.md and positive/branching.md (5). The movement is carried to the
observables on both sides, and each difference is paid by the gap on its side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory Finset
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Ratio.Trace.Shift

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal} {a b : ℤ}
  {F X Z : SpinConfiguration N → ℝ} {s l T : ℕ} {γ : Site → ℝ} {m M : ℝ}

theorem form_add_right (hr : IsReflectionPositiveState ν.toMeasure) {G G' : SpinConfiguration N → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hG' : Continuous G') :
    form ν n a F (G + G') = form ν n a F G + form ν n a F G' := by
  rw [form_comm hr hF (hG.add hG'), form_add_left hG hG' hF, form_comm hr hG hF, form_comm hr hG' hF]

theorem form_smul_right (hr : IsReflectionPositiveState ν.toMeasure) {G : SpinConfiguration N → ℝ}
    (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
    form ν n a F (t • G) = t * form ν n a F G := by
  rw [form_comm hr hF (hG.const_smul t), form_smul_left, form_comm hr hG hF]

/-- The mean of an insertion between two moved observables, the lower one reflected. -/
def bridge (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal) (a : ℤ) (hF : Continuous F)
    (hX : Continuous X) (hZ : Continuous Z) : Shifts →ₗ[ℝ] Shifts →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun c d => form ν n a (F * act d Z) (act c X))
    (fun c c' d => by
      rw [map_add, LinearMap.add_apply]
      exact form_add_right hr (hF.mul (continuous_act d hZ)) (continuous_act c hX) (continuous_act c' hX))
    (fun t c d => by
      rw [map_smul, LinearMap.smul_apply]
      exact form_smul_right hr (hF.mul (continuous_act d hZ)) (continuous_act c hX) t)
    (fun c d d' => by
      rw [map_add, LinearMap.add_apply, mul_add]
      exact form_add_left (hF.mul (continuous_act d hZ)) (hF.mul (continuous_act d' hZ))
        (continuous_act c hX))
    (fun t c d => by
      rw [map_smul, LinearMap.smul_apply, mul_smul_comm]
      exact form_smul_left t _ _)

theorem bridge_apply (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F)
    (hX : Continuous X) (hZ : Continuous Z) (c d : Shifts) :
    bridge hr n a hF hX hZ c d = form ν n a (F * act d Z) (act c X) := rfl

/-- The movement of the insertion is the opposite movement of the two sides. -/
theorem bridge_shift (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F)
    (hX : Continuous X) (hZ : Continuous Z) (z : Site) :
    ∫ σ, reflect n a X σ * (Ratio.Trace.Shift.shift z F σ * Z σ) ∂ν.toMeasure =
      bridge hr n a hF hX hZ (tau (turn n z)) (tau (-z)) := by
  have hs (c : Site) {G : SpinConfiguration N → ℝ} (hG : Continuous G) :
      Continuous (Ratio.Trace.Shift.shift c G) :=
    hG.comp (continuous_pi fun x => continuous_apply (x + c))
  have hc : Continuous fun σ => reflect n a X σ * (Ratio.Trace.Shift.shift z F σ * Z σ) :=
    (continuous_mirror hX n a).mul ((hs z hF).mul hZ)
  rw [bridge_apply, act_tau, act_tau, ← integral_preserving (stationary hr (-z)) hc]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h1 : (fun x => σ (x + -z)) ∘ n.mirror a = fun x => (σ ∘ n.mirror a) (x + turn n z) := by
    funext x
    simp only [Function.comp_apply]
    congr 1
    simp only [Normal.mirror, turn, map_add, map_sub, map_zsmul, n.ht_v, smul_eq_mul]
    module
  have h2 : (fun x => (fun y => σ (y + -z)) (x + z)) = σ := funext fun x => by
    simp only [add_neg_cancel_right]
  simp only [reflect, shift_apply, Pi.mul_apply, h1, h2]
  ring

theorem turn_add (n : Normal) (x y : Site) : turn n (x + y) = turn n x + turn n y := by
  simp only [turn, map_add, add_smul]
  abel

/-- The adjoint of the translations as a homomorphism. -/
def turnHom (n : Normal) : Site →+ Site := AddMonoidHom.mk' (turn n) (turn_add n)

theorem step_height (hn : Steep ν n) {c : Site} (hc : IsStep c) : |n.ht c| ≤ 2 := by
  have h1 (c : Site) (hc : IsStep c) (i : Fin 3) : |c i| ≤ 1 := by
    obtain ⟨j, t, ht, rfl⟩ := hc
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same]
      rcases ht with rfl | rfl <;> simp
    · rw [Pi.single_eq_of_ne h]
      simp
  obtain ⟨i, hi⟩ : ∃ i, n.v i ≠ 0 := by
    by_contra! h
    have h2 := n.ht_v
    rw [show n.v = 0 from funext h, map_zero] at h2
    norm_num at h2
  have h3 : n.ht c * n.v i = c i + turn n c i := by
    simp only [turn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h4 := h1 c hc i
  have h5 := h1 _ (hn c hc).1 i
  have h6 : 1 ≤ |n.v i| := Int.one_le_abs hi
  calc |n.ht c| ≤ |n.ht c| * |n.v i| := le_mul_of_one_le_right (abs_nonneg _) h6
    _ = |c i + turn n c i| := by rw [← abs_mul, h3]
    _ ≤ 2 := (abs_add_le _ _).trans (by linarith)

/-- The common corner of the cube of the shifts. -/
def base (s : ℕ) : Site := fun _ => (s:ℤ)

theorem base_height (hn : Steep ν n) (s : ℕ) : |n.ht (base s)| ≤ 6 * s := by
  have h1 : base s = ∑ i : Fin 3, s • (Pi.single i 1 : Site) := by
    funext j
    simp [base, Finset.sum_apply, Pi.single_apply]
  have h2 (i : Fin 3) := step_height hn (c := Pi.single i 1) ⟨i, 1, .inl rfl, rfl⟩
  rw [h1, Fin.sum_univ_three, map_add, map_add, map_nsmul, map_nsmul, map_nsmul]
  simp only [nsmul_eq_mul, ← mul_add]
  rw [abs_mul, Nat.abs_cast, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have := abs_add_three (n.ht (Pi.single 0 1)) (n.ht (Pi.single 1 1)) (n.ht (Pi.single 2 1))
  linarith [h2 0, h2 1, h2 2]

/-- The differences of an observable behind a gap. -/
theorem gap_bound (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n)
    {u : Fin 3 → Site} (hu : ∀ i, IsStep (u i)) (hT : 8 * s ≤ T) {α : Fin 3 → ℕ}
    (hα : α ∈ orders s) {p : Site} (hp : |n.ht p| ≤ 6 * s)
    (hZ : Above n (b + 6 * s + 6 * T) Z) :
    Above n b (act (tau p * differ u α) Z) ∧ size ν n b (act (tau p * differ u α) Z) ≤
      (∏ i, (288 * α i / T : ℝ) ^ α i) * size ν n (b + 6 * s + 6 * T) Z := by
  have h1 := differ_bound hr hn hu hT hα
  have h2 : tau p * differ u α =
      differ u α * tau n.v ^ (3 * T) * tau (p - (3 * T) • n.v) := by
    rw [← tau_nsmul, mul_assoc, ← tau_add, add_sub_cancel, mul_comm]
  have h3 : n.ht (p - (3 * T) • n.v) = n.ht p - 6 * T := by
    rw [map_sub, map_nsmul, n.ht_v, nsmul_eq_mul]
    push_cast
    ring
  have h4 := abs_le.mp hp
  have h5 : Above n b (Ratio.Trace.Shift.shift (p - (3 * T) • n.v) Z) :=
    (hZ.shift _).mono (by rw [h3]; omega)
  rw [h2, act_mul, act_tau]
  refine ⟨h1.above h5, (h1.bound h5).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  rw [size_shift hr hZ.continuous]
  exact size_mono hr hZ (by rw [h3]; omega)

/-- The insertion with weights that cancel the low moments. -/
theorem bridge_bound (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n) (hab : a ≤ b)
    (hF : Within n a b F) (hM : ∀ σ, |F σ| ≤ M) (hT : 8 * s ≤ T) (hT' : 3456 * s ≤ T) (hT₀ : 0 < T)
    (hX : Above n (a + 6 * s + 6 * T) X) (hZ : Above n (b + 6 * s + 6 * T) Z)
    (hγ : Cancels s l m γ) :
    |∑ z ∈ Table.Smooth.box s, γ z * bridge hr n a hF.continuous hX.continuous hZ.continuous
      (tau (turn n z)) (tau (-z))| ≤ m * (64 * (3456 * s / T) ^ l) *
        (M * (size ν n (a + 6 * s + 6 * T) X * size ν n (b + 6 * s + 6 * T) Z)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ν.toMeasure.nonempty_of_neZero.some)
  set B := bridge hr n a hF.continuous hX.continuous hZ.continuous
  let u (i : Fin 3) : Site := turn n (Pi.single i 1)
  let u' (i : Fin 3) : Site := Pi.single i (-1)
  have hu' (i : Fin 3) : IsStep (u' i) := ⟨i, -1, .inr rfl, rfl⟩
  have hu (i : Fin 3) : IsStep (u i) := (hn _ ⟨i, 1, .inl rfl, rfl⟩).1
  let p : Site := turn n (-base s)
  have hp' : |n.ht (base s)| ≤ 6 * s := base_height hn s
  have hp : |n.ht p| ≤ 6 * s := by
    have h1 : n.ht p = -n.ht (base s) := by
      simp only [p, turn, map_sub, map_zsmul, map_neg, n.ht_v, smul_eq_mul]
      ring
    rwa [h1, abs_neg]
  let C (z : Site) (α : Fin 3 → ℕ) : ℝ := ∏ i, ((corner s z i).choose (α i) : ℝ)
  let A (α : Fin 3 → ℕ) : Shifts := tau p * differ u α
  let A' (β : Fin 3 → ℕ) : Shifts := tau (base s) * differ u' β
  have hz (z : Site) (hz : z ∈ Table.Smooth.box s) :
      z = -base s + ∑ i, corner s z i • (Pi.single i 1 : Site) := by
    funext j
    have h1 := corner_cast hz j
    have h2 : (∑ i, corner s z i • (Pi.single i 1 : Site)) j = corner s z j := by
      rw [Finset.sum_apply, sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    simp only [Pi.add_apply, h2, base, Pi.neg_apply]
    omega
  have e1 (z : Site) (hzb : z ∈ Table.Smooth.box s) :
      tau (turn n z) = ∑ α ∈ orders s, C z α • A α := by
    have h1 : turn n z = p + ∑ i, corner s z i • u i := by
      have h2 := congrArg (turnHom n) (hz z hzb)
      rw [map_add, map_sum] at h2
      simp only [map_nsmul] at h2
      exact h2
    rw [h1]
    exact expand u p (corner_le hzb)
  have e2 (z : Site) (hzb : z ∈ Table.Smooth.box s) :
      tau (-z) = ∑ β ∈ orders s, C z β • A' β := by
    have h1 : -z = base s + ∑ i, corner s z i • u' i := by
      have h2 := congrArg Neg.neg (hz z hzb)
      rw [neg_add, neg_neg, ← sum_neg_distrib] at h2
      refine h2.trans (congrArg _ (sum_congr rfl fun i _ => ?_))
      rw [← smul_neg, ← Pi.single_neg]
    rw [h1]
    exact expand u' (base s) (corner_le hzb)
  have e3 : ∑ z ∈ Table.Smooth.box s, γ z * B (tau (turn n z)) (tau (-z)) =
      ∑ α ∈ orders s, ∑ β ∈ orders s,
        (∑ z ∈ Table.Smooth.box s, γ z * (C z α * C z β)) * B (A α) (A' β) := by
    have h1 (z : Site) (hzb : z ∈ Table.Smooth.box s) : γ z * B (tau (turn n z)) (tau (-z)) =
        ∑ α ∈ orders s, ∑ β ∈ orders s, γ z * (C z α * C z β) * B (A α) (A' β) := by
      rw [e1 z hzb, e2 z hzb]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by ring
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun β _ => (sum_mul _ _ _).symm
  let x : ℝ := 1728 * s / T
  have hx : 0 ≤ x := by positivity
  have hT₁ : (0:ℝ) < T := by exact_mod_cast hT₀
  have hx' : 2 * x ≤ 1 := by
    have : (3456 * s : ℝ) ≤ T := by exact_mod_cast hT'
    unfold x
    rw [mul_div_assoc', div_le_one hT₁]
    linarith
  set S := M * (size ν n (a + 6 * s + 6 * T) X * size ν n (b + 6 * s + 6 * T) Z) with hS
  have hS0 : 0 ≤ S := mul_nonneg hM0 (mul_nonneg size_nonneg size_nonneg)
  have hm : 0 ≤ m := (sum_nonneg fun _ _ => abs_nonneg _).trans hγ.mass
  have term (α : Fin 3 → ℕ) (hα : α ∈ orders s) (β : Fin 3 → ℕ) (hβ : β ∈ orders s) :
      |(∑ z ∈ Table.Smooth.box s, γ z * (C z α * C z β)) * B (A α) (A' β)| ≤
        m * S * (if l ≤ ∑ i, α i + ∑ i, β i then (∏ i, x ^ α i) * ∏ i, x ^ β i else 0) := by
    split_ifs with hl
    · obtain ⟨g1, g2⟩ := gap_bound hr hn hu hT hα hp hX
      obtain ⟨g3, g4⟩ := gap_bound hr hn hu' hT hβ hp' hZ
      let D (α : Fin 3 → ℕ) : ℝ := ∏ i, (288 * α i / T : ℝ) ^ α i
      have hD (α : Fin 3 → ℕ) : 0 ≤ D α := prod_nonneg fun _ _ => by positivity
      have hB : |B (A α) (A' β)| ≤ D α * D β * S := by
        have h1 := form_le hr (above_mul hF.above (g3.mono hab)) g1
        have h2 := size_mul hr hab hF hM g3
        refine h1.trans ((mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left g4 hM0)) g2 size_nonneg
          (mul_nonneg hM0 (mul_nonneg (hD β) size_nonneg))).trans_eq ?_)
        rw [hS]
        ring
      have hC (z : Site) (hzb : z ∈ Table.Smooth.box s) (α : Fin 3 → ℕ) :
          0 ≤ C z α ∧ C z α * D α ≤ ∏ i, x ^ α i := by
        refine ⟨prod_nonneg fun _ _ => Nat.cast_nonneg _, ?_⟩
        rw [← prod_mul_distrib]
        exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => coefficient (corner_le hzb i) T
      rw [abs_mul]
      calc _ ≤ (∑ z ∈ Table.Smooth.box s, |γ z| * (C z α * C z β)) * (D α * D β * S) := by
            refine mul_le_mul ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hzb => ?_)) hB
              (abs_nonneg _) (sum_nonneg fun z hzb => mul_nonneg (abs_nonneg _)
                (mul_nonneg (hC z hzb α).1 (hC z hzb β).1))
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hC z hzb α).1 (hC z hzb β).1)]
        _ = ∑ z ∈ Table.Smooth.box s, |γ z| * ((C z α * D α) * (C z β * D β) * S) := by
            rw [sum_mul]
            exact sum_congr rfl fun z _ => by ring
        _ ≤ ∑ z ∈ Table.Smooth.box s, |γ z| * ((∏ i, x ^ α i) * (∏ i, x ^ β i) * S) := by
            refine sum_le_sum fun z hzb => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hC z hzb α).2 (hC z hzb β).2
              (mul_nonneg (hC z hzb β).1 (hD β)) (prod_nonneg fun _ _ => by positivity)) hS0
        _ ≤ m * ((∏ i, x ^ α i) * (∏ i, x ^ β i) * S) := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right hγ.mass
              (mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => by positivity)
                (prod_nonneg fun _ _ => by positivity)) hS0)
        _ = _ := by ring
    · rw [hγ.orders (not_le.mp hl), zero_mul, abs_zero, mul_zero]
  rw [e3]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun α hα => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun β hβ => term α hα β hβ)).trans ?_)
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (tail_sum hx hx' l s) (mul_nonneg hm hS0)).trans_eq ?_
  rw [show 2 * x = 3456 * s / T by unfold x; ring]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
