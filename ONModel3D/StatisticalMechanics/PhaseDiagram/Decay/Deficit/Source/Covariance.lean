module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic

/-! The covariance of the two blocks is the deficit of the fourth moment, and both
blocks have the same covariance with an amplitude, discovery/front.md (1), (2). Only
the internal symmetry is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {S T : Finset Site} {f g : Site → ℝ}

/-- The mixed square moment of two summed fields. -/
def mixed (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site) (f : Site → ℝ)
    (T : Finset Site) (g : Site → ℝ) (k l : Fin N) : ℝ :=
  ∫ σ, weightedSpin S f σ k ^ 2 * weightedSpin T g σ l ^ 2 ∂ν.toMeasure

private theorem cont (S : Finset Site) (f : Site → ℝ) (k : Fin N) :
    Continuous fun σ : SpinConfiguration N => weightedSpin S f σ k :=
  continuous_weightedSpin_apply N S f k

theorem cont_sq (S : Finset Site) (f : Site → ℝ) (k : Fin N) :
    Continuous fun σ : SpinConfiguration N => weightedSpin S f σ k ^ 2 := (cont S f k).pow 2

theorem cont_mixed (S : Finset Site) (f : Site → ℝ) (T : Finset Site) (g : Site → ℝ) (k l : Fin N) :
    Continuous fun σ : SpinConfiguration N => weightedSpin S f σ k ^ 2 * weightedSpin T g σ l ^ 2 :=
  (cont_sq S f k).mul (cont_sq T g l)

theorem mixed_permute (h : IsSpinSymmetric ν) (π : Equiv.Perm (Fin N)) (k l : Fin N) :
    mixed ν S f T g (π k) (π l) = mixed ν S f T g k l := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π.symm
  have hU (v : SpinSpace N) (c : Fin N) : U v c = v (π c) := by
    simp [U, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  have := h.integral_rotate U (((cont S f k).pow 2).mul ((cont T g l).pow 2))
  simpa only [mixed, Pi.mul_apply, Pi.pow_apply, weightedSpin_rotate, hU] using this

theorem mixed_diag (h : IsSpinSymmetric ν) (k i : Fin N) :
    mixed ν S f T g k k = mixed ν S f T g i i := by
  have := mixed_permute (S := S) (f := f) (T := T) (g := g) h (Equiv.swap i k) i i
  rwa [Equiv.swap_apply_left] at this

theorem mixed_off (h : IsSpinSymmetric ν) (hij : i ≠ j) {k l : Fin N} (hkl : k ≠ l) :
    mixed ν S f T g k l = mixed ν S f T g i j := by
  let a := Equiv.swap i k j
  have ha : k ≠ a := by
    intro hk
    have h1 := congrArg (Equiv.swap i k) hk
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h1
    exact hij h1
  have := mixed_permute (S := S) (f := f) (T := T) (g := g) h (Equiv.swap a l * Equiv.swap i k) i j
  rwa [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne ha hkl, Equiv.swap_apply_left] at this

theorem mean_square (h : IsSpinSymmetric ν) (k i : Fin N) :
    (∫ σ, weightedSpin S f σ k ^ 2 ∂ν.toMeasure) = ∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure :=
  h.swap_integral S f k i (continuous_id.pow 2)

/-- A rotation by the angle `π / 4`. -/
theorem mixed_turn (h : IsSpinSymmetric ν) (hij : i ≠ j) :
    2 * (∫ σ, weightedSpin S f σ i * weightedSpin S f σ j *
      (weightedSpin T g σ i * weightedSpin T g σ j) ∂ν.toMeasure) =
      mixed ν S f T g i i - mixed ν S f T g i j := by
  let U := planeRotation hij (Real.pi / 4)
  let a (σ : SpinConfiguration N) := weightedSpin S f σ
  let b (σ : SpinConfiguration N) := weightedSpin T g σ
  let F (σ : SpinConfiguration N) := a σ i ^ 2 * b σ i ^ 2 + a σ j ^ 2 * b σ j ^ 2
  let G (σ : SpinConfiguration N) := a σ i * a σ j * (b σ i * b σ j)
  have ha := cont (N := N) S f
  have hb := cont (N := N) T g
  have hF : Continuous F :=
    (((ha i).pow 2).mul ((hb i).pow 2)).add (((ha j).pow 2).mul ((hb j).pow 2))
  have hG : Continuous G := ((ha i).mul (ha j)).mul ((hb i).mul (hb j))
  have hr := h.integral_rotate U hF
  have hs : (√2 / 2 : ℝ) ^ 4 = 1 / 4 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    rw [show (√2 / 2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 / 16 by ring, this]
    norm_num
  have he (σ : SpinConfiguration N) : F (rotate U σ) = 1 / 2 * (F σ +
      (a σ i ^ 2 * b σ j ^ 2 + a σ j ^ 2 * b σ i ^ 2)) + 2 * G σ := by
    simp only [F, G, a, b, weightedSpin_rotate, U, planeRotation_first, planeRotation_second,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination (2 * (a σ i ^ 2 + a σ j ^ 2) * (b σ i ^ 2 + b σ j ^ 2) +
      8 * (a σ i * a σ j * (b σ i * b σ j))) * hs
  have hK : Continuous fun σ => a σ i ^ 2 * b σ j ^ 2 + a σ j ^ 2 * b σ i ^ 2 :=
    (((ha i).pow 2).mul ((hb j).pow 2)).add (((ha j).pow 2).mul ((hb i).pow 2))
  simp only [he] at hr
  rw [mean_add (F := fun σ => 1 / 2 * (F σ + (a σ i ^ 2 * b σ j ^ 2 + a σ j ^ 2 * b σ i ^ 2)))
    (G := fun σ => 2 * G σ) (continuous_const.mul (hF.add hK)) (continuous_const.mul hG),
    integral_const_mul,
    integral_const_mul, mean_add hF hK] at hr
  have h1 : (∫ σ, F σ ∂ν.toMeasure) = 2 * mixed ν S f T g i i := by
    refine (mean_add (((ha i).pow 2).mul ((hb i).pow 2))
      (((ha j).pow 2).mul ((hb j).pow 2))).trans ?_
    change mixed ν S f T g i i + mixed ν S f T g j j = _
    rw [mixed_diag h j i]
    ring
  have h2 : (∫ σ, (a σ i ^ 2 * b σ j ^ 2 + a σ j ^ 2 * b σ i ^ 2) ∂ν.toMeasure) =
      2 * mixed ν S f T g i j := by
    refine (mean_add (((ha i).pow 2).mul ((hb j).pow 2))
      (((ha j).pow 2).mul ((hb i).pow 2))).trans ?_
    change mixed ν S f T g i j + mixed ν S f T g j i = _
    rw [mixed_off h hij hij.symm]
    ring
  rw [h1, h2] at hr
  change 2 * (∫ σ, G σ ∂ν.toMeasure) = _
  linarith

/-- The fourth moment fixes the mixed one. -/
theorem mixed_same (h : IsSpinSymmetric ν) (hij : i ≠ j) :
    mixed ν S f S f i j = (∫ σ, weightedSpin S f σ i ^ 4 ∂ν.toMeasure) / 3 := by
  have h1 := mixed_turn (S := S) (f := f) (T := S) (g := f) h hij
  have h2 : (∫ σ, weightedSpin S f σ i * weightedSpin S f σ j *
      (weightedSpin S f σ i * weightedSpin S f σ j) ∂ν.toMeasure) = mixed ν S f S f i j :=
    integral_congr_ae (.of_forall fun σ => by beta_reduce; ring)
  have h3 : mixed ν S f S f i i = ∫ σ, weightedSpin S f σ i ^ 4 ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => by beta_reduce; ring)
  rw [h2, h3] at h1
  linarith

theorem card_others (hij : i ≠ j) :
    (((Finset.univ.filter fun k : Fin N => k ≠ i ∧ k ≠ j).card : ℕ) : ℝ) = N - 2 := by
  have he : (Finset.univ.filter fun k : Fin N => k ≠ i ∧ k ≠ j) = ({i,j} : Finset (Fin N))ᶜ := by
    ext k
    simp
  have h := Finset.card_add_card_compl ({i,j} : Finset (Fin N))
  rw [Finset.card_pair hij, Fintype.card_fin, ← he] at h
  have : (2:ℝ) + ((Finset.univ.filter fun k : Fin N => k ≠ i ∧ k ≠ j).card : ℕ) = N := by
    exact_mod_cast h
  linarith

theorem mean_plane (h : IsSpinSymmetric ν) :
    (∫ σ, plane S f i j σ ∂ν.toMeasure) = 2 * ∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure := by
  unfold plane
  rw [mean_add (cont_sq S f i) (cont_sq S f j), mean_square h j i]
  ring

theorem link_plane_others (h : IsSpinSymmetric ν) (hij : i ≠ j) :
    link ν.toMeasure (plane S f i j) (others T g i j) = 2 * (N - 2) *
      ((∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure) * (∫ σ, weightedSpin T g σ i ^ 2 ∂ν.toMeasure) -
        mixed ν S f T g i j) := by
  have hab := cont_mixed (N := N) S f T g
  have hs (k : Fin N) : Continuous fun σ : SpinConfiguration N =>
      weightedSpin S f σ i ^ 2 * weightedSpin T g σ k ^ 2 +
        weightedSpin S f σ j ^ 2 * weightedSpin T g σ k ^ 2 := (hab i k).add (hab j k)
  have h1 : (∫ σ, plane S f i j σ * others T g i j σ ∂ν.toMeasure) =
      -((N - 2) * (2 * mixed ν S f T g i j)) := by
    have he (σ : SpinConfiguration N) : plane S f i j σ * others T g i j σ =
        -∑ k with k ≠ i ∧ k ≠ j, (weightedSpin S f σ i ^ 2 * weightedSpin T g σ k ^ 2 +
          weightedSpin S f σ j ^ 2 * weightedSpin T g σ k ^ 2) := by
      rw [plane, others, mul_neg, Finset.mul_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ => by ring)
    simp only [he]
    rw [integral_neg, mean_sum _ hs]
    congr 1
    rw [← card_others hij, ← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun k hk => ?_
    obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hk).2
    refine (mean_add (hab i k) (hab j k)).trans ?_
    change mixed ν S f T g i k + mixed ν S f T g j k = _
    rw [mixed_off h hij hi.symm, mixed_off h hij hj.symm]
    ring
  have h3 : (∫ σ, others T g i j σ ∂ν.toMeasure) =
      -((N - 2) * ∫ σ, weightedSpin T g σ i ^ 2 ∂ν.toMeasure) := by
    unfold others
    rw [integral_neg, mean_sum _ (cont_sq T g), ← card_others hij, ← nsmul_eq_mul]
    exact congrArg Neg.neg (Finset.sum_eq_card_nsmul fun k _ => mean_square h k i)
  rw [link, h1, mean_plane h, h3]
  ring

/-- The covariance of the two blocks is the deficit of the fourth moment. -/
theorem link_blocks (h : IsSpinSymmetric ν) (hij : i ≠ j) :
    link ν.toMeasure (plane S f i j) (others S f i j) = 2 * (N - 2) *
      ((∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure) ^ 2 -
        (∫ σ, weightedSpin S f σ i ^ 4 ∂ν.toMeasure) / 3) := by
  rw [link_plane_others h hij, mixed_same h hij, sq]

theorem source_deficit {β : ℝ} (h : Setting β ν i j) : SourceDeficit i j ν := by
  intro φ hφ R hR
  obtain ⟨S, -, hS⟩ := exists_sites (N := N) hφ.compact hR
  have := link_blocks (S := S) (f := weight φ R)
    (spinSymmetric_of_isotropic h.state.isotropic) h.ne
  rw [front_eq hS, rest_eq hS]
  simp only [variance, hS]
  exact this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
