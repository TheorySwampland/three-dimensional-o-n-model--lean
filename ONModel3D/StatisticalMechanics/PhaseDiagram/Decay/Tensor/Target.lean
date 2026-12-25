module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Null

/-! The three-point function averaged over a ball around the axis at `M` times the
qualified radius is at most the second-charge amplitude there times the
Gaussian norm of two ordinary windows, tensor/apply.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter MeasureTheory Set
open Growth (table triple Profile)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ → ℕ} {ρ C₀ : ℝ} {M r : ℕ}

/-- The ball of radius `M / 4` around `M` times the first axis, in units of `r`. -/
def IsTarget (M r : ℕ) (x : Site) : Prop :=
  ‖point r x - (M:ℝ) • QuantumFieldTheory.SpinField.OrderedPhase.Newton.axis 0‖ ≤ M / 4

open Classical in
/-- The indicator of the target ball. -/
def target (M r : ℕ) (x : Site) : ℝ := if IsTarget M r x then 1 else 0

theorem target_nonneg (x : Site) : 0 ≤ target M r x := by
  unfold target
  split_ifs <;> norm_num

theorem target_le (x : Site) : target M r x ≤ 1 := by
  unfold target
  split_ifs <;> norm_num

theorem abs_target_le (x : Site) : |target M r x| ≤ 1 := by
  rw [abs_of_nonneg (target_nonneg x)]
  exact target_le x

theorem isTarget_of_ne {x : Site} (hx : target M r x ≠ 0) : IsTarget M r x := by
  unfold target at hx
  split_ifs at hx with h
  · exact h
  · exact absurd rfl hx

theorem IsTarget.low {x : Site} (h : IsTarget M r x) (hr : 0 < r) :
    3 / 4 * (M:ℝ) * r ≤ x 0 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h1 := (abs_apply_le _ 0).trans h
  have h2 : (point r x - (M:ℝ) • QuantumFieldTheory.SpinField.OrderedPhase.Newton.axis 0) 0 =
      (x 0 : ℝ) / r - M := by
    simp [QuantumFieldTheory.SpinField.OrderedPhase.Newton.axis,point_apply]
  rw [h2] at h1
  have h3 := (abs_le.mp h1).1
  rw [← le_div_iff₀ hr']
  linarith

theorem IsTarget.box {x : Site} (h : IsTarget M r x) (hr : 0 < r) : x ∈ box (2 * M * r) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have h2 : ‖point r x‖ ≤ 2 * M := by
    have h3 : ‖(M:ℝ) • QuantumFieldTheory.SpinField.OrderedPhase.Newton.axis 0‖ = M := by
      rw [norm_smul,QuantumFieldTheory.SpinField.OrderedPhase.Newton.axis]
      simp
    have h4 := norm_le_norm_sub_add (point r x)
      ((M:ℝ) • QuantumFieldTheory.SpinField.OrderedPhase.Newton.axis 0)
    have h5 : ‖point r x - (M:ℝ) • QuantumFieldTheory.SpinField.OrderedPhase.Newton.axis 0‖ ≤
      M / 4 := h
    linarith
  rw [Pressure.box_mem_iff]
  intro l
  have h3 := (abs_apply_le (point r x) l).trans h2
  rw [point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hr',abs_le] at h3
  exact ⟨by exact_mod_cast h3.1,by exact_mod_cast h3.2⟩

theorem target_sum_le (hM : 1 ≤ M) (hr : 1 ≤ r) (B : Finset Site) {θ : Site → Site}
    (hθ : Function.Injective θ) :
    ∑ x ∈ B, target M r (θ x) ≤ 27 * (2 * M) ^ 3 * r ^ 3 := by
  classical
  have h1 : ∑ x ∈ B, target M r (θ x) = ((B.filter fun x => IsTarget M r (θ x)).card : ℝ) := by
    simp only [target,Finset.sum_boole]
  have h2 : (B.filter fun x => IsTarget M r (θ x)).card ≤ (box (2 * M * r)).card :=
    Finset.card_le_card_of_injOn θ (fun x hx => ((Finset.mem_filter.mp hx).2).box hr) hθ.injOn
  rw [h1]
  refine (Nat.cast_le.mpr h2).trans ((card_box_le (by omega) hr).trans_eq ?_)
  push_cast
  ring

theorem target_pairing (p : Profile i j ν) (hF : IsFlat i j ν ρ C₀ R) (hM : 1 ≤ M) (L : ℕ) :
    ∀ᶠ n in atTop, |pairing i j ν (box (L * R n)) (target M (R n))
      (target M (R n) ∘ mirror 0 1 (M * R n : ℕ))| ≤
        139968 * M ^ 5 * ((R n) ^ 6 * axial i j ν (R n)) := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  filter_upwards [hF.newton (M / 2) (4 * L) (1 / M) (by positivity) (by positivity),
    hF.tendsto.eventually_ge_atTop 1] with n h1 hn
  set r := R n
  set B := box (L * r)
  set θ := mirror 0 1 ((M * r : ℕ) : ℤ)
  have hr : (0:ℝ) < r := by exact_mod_cast hn
  have ha : 0 < axial i j ν r := p.pos _
  have hterm (u : Site) (hu : u ∈ B) (x : Site) (hx : x ∈ B) :
      |target M r u * target M r (θ x) * charge i j 1 ν (x - u)| ≤
        target M r u * target M r (θ x) * (3 / M * axial i j ν r) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (target_nonneg _) (target_nonneg _))]
    by_cases h2 : target M r u = 0
    · simp [h2]
    by_cases h3 : target M r (θ x) = 0
    · simp [h3]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (target_nonneg _) (target_nonneg _))
    have h4 := (isTarget_of_ne h2).low hn
    have h5 := (isTarget_of_ne h3).low hn
    have h6 : ((θ x 0 : ℤ) : ℝ) = M * r - x 0 := by
      simp only [θ,mirror_apply]
      push_cast
      ring
    rw [h6] at h5
    have h7 : (M:ℝ) / 2 ≤ ‖point r (x - u)‖ := by
      refine le_trans ?_ (abs_apply_le _ 0)
      rw [point_apply,abs_div,Nat.abs_cast,le_div_iff₀ hr]
      push_cast [Pi.sub_apply]
      exact le_trans (by linarith) (neg_le_abs _)
    have h8 : ‖point r (x - u)‖ ≤ 4 * L := by
      rw [point_sub]
      linarith [norm_sub_le (point r x) (point r u),norm_point_le hn hx,norm_point_le hn hu]
    have h9 := (abs_le.mp (h1 _ h7 h8)).2
    have h10 : ‖point r (x - u)‖⁻¹ ≤ 2 / M := by
      rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) h7) (by positivity),inv_div]
      exact h7
    have h11 : 0 ≤ charge i j 1 ν (x - u) := p.one u x ▸ p.nonneg _ _
    rw [abs_of_nonneg h11,← div_le_iff₀ ha]
    calc _ ≤ 2 / (M:ℝ) + 1 / M := by linarith
      _ = _ := by ring
  rw [pairing]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u hu =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (hterm u hu))).trans ?_)
  have h2 := target_sum_le (θ := id) hM hn B Function.injective_id
  have h3 := target_sum_le (θ := θ) hM hn B (mirror_involutive _ _ _).injective
  have h4 (x : Site) : 0 ≤ target M r x := target_nonneg x
  have h5 : (∑ u ∈ B, ∑ x ∈ B, target M r u * target M r (θ x) * (3 / M * axial i j ν r)) =
      (∑ u ∈ B, target M r (id u)) * (∑ x ∈ B, target M r (θ x)) * (3 / M * axial i j ν r) := by
    rw [Finset.sum_mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
  rw [h5]
  calc _ ≤ 27 * (2 * (M:ℝ)) ^ 3 * r ^ 3 * (27 * (2 * M) ^ 3 * r ^ 3) *
        (3 / M * axial i j ν r) := by
        gcongr
        exact Finset.sum_nonneg fun x _ => h4 _
    _ = _ := by
      field_simp
      ring

theorem target_triple (h : Threshold.BoundaryState β ν) (p : Profile i j ν)
    (hF : IsFlat i j ν ρ C₀ R) (hM : 1 ≤ M) {L : ℕ} (hL : 2 * M ≤ L) :
    ∀ᶠ n in atTop, ∑ q ∈ box (3 * L * R n) ×ˢ box (3 * L * R n),
      target M (R n) q.1 * target M (R n) q.2 * triple i j ν 0 q.1 q.2 ≤
        double i j ν (M * R n) * (279937 * M ^ 5 * ((R n) ^ 6 * axial i j ν (R n))) := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  filter_upwards [target_pairing p hF hM (3 * L),wick_small hF.wick (3 * L) one_pos one_pos,
    hF.tendsto.eventually_ge_atTop 1] with n h1 h2 hn
  set r := R n
  set B := box (3 * L * r)
  set θ := mirror 0 1 ((M * r : ℕ) : ℤ)
  have hsupp (x : Site) (hx : target M r x ≠ 0) :
      ((M * r : ℕ) : ℤ) ≤ 2 * (1 * x 0) ∧ x ∈ B ∧ θ x ∈ B := by
    have h3 := isTarget_of_ne hx
    have h4 := h3.low hn
    refine ⟨?_,?_⟩
    · have h5 : ((M * r : ℕ) : ℝ) ≤ 2 * (1 * x 0) := by
        push_cast
        have : (0:ℝ) ≤ M * r := by positivity
        linarith
      exact_mod_cast h5
    · have h5 : x ∈ box (L * r) := by
        have h6 := h3.box hn
        rw [Pressure.box_mem_iff] at h6 ⊢
        have h7 : 2 * M * r ≤ L * r := Nat.mul_le_mul_right _ hL
        intro l
        have := h6 l
        omega
      have h6 := mirror_box (k := 0) (e := 1) (q := L * r) (m := M * r) (.inl rfl)
        (Nat.mul_le_mul_right _ (by omega)) h5
      rwa [← mul_assoc] at h6
  have hsq := triple_sq_le (i := i) (j := j) (ν := ν) (B := B) (f := target M r)
    (g := target M r) (k := 0) (e := 1) (m := ((M * r : ℕ) : ℤ)) (Growth.reflected h).1 (.inl rfl)
    (Int.natCast_nonneg _) hsupp hsupp
  rw [charge_mirror h p (.inl rfl),four_split] at hsq
  have h3 := h2 (target M r) (target M r) (target M r ∘ θ) (target M r ∘ θ) abs_target_le
    abs_target_le (fun _ => abs_target_le _) (fun _ => abs_target_le _)
  have h4 := (abs_le.mp h3).2
  have h5 : pairing i j ν B (target M r) (target M r ∘ θ) *
      pairing i j ν B (target M r) (target M r ∘ θ) ≤
        (139968 * M ^ 5 * (r ^ 6 * axial i j ν r)) ^ 2 := by
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hb := (p.double_pos (M * r)).le
  have ha := (p.pos r).le
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq (hsq.trans ?_) (by positivity))
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  set X := (r:ℝ) ^ 6 * axial i j ν r
  have hX : 0 ≤ X := by positivity
  have h6 : X ^ 2 ≤ (M ^ 5 * X) ^ 2 := pow_le_pow_left₀ hX
    (le_mul_of_one_le_left hX (one_le_pow₀ hM')) 2
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
