module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Window

/-! One probability on translations keeps the reflected square of every observable of a half
space up to a constant, plateau/spread.md (2). There is no restriction on the transverse
extent of the observable. The proof uses only the reflections of the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open MeasureTheory
open Duration (Window)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_split complex_continuous)
open scoped ComplexConjugate

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {k : Fin 3} {up : Bool}
  {D r : ℕ} {U : SpinConfiguration N → ℂ}

/-- One probability on translations for all observables of finitely many sites whose
distance from the plane is at least half of the distance `D` of the origin. -/
def SpreadHalf (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ κ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ D r : ℕ, 1 ≤ r → 8 * r ≤ D → D ≤ κ * r → ∀ (k : Fin 3) (up : Bool),
    ∃ μ : Window, IsSource μ r ∧ (∀ x, μ x ≤ C / (D : ℝ) ^ 3) ∧
      ∀ (U : SpinConfiguration N → ℂ) (S : Finset Site), Continuous U → DependsOn U (S : Set Site) →
        (S : Set Site) ⊆ side k up D → echo ν U (.axis k) (height up (2 * D)) ≤
          C * echo ν (spread μ U) (.axis k) (height up (2 * D - 1))

/-- The reflected square of a complex observable in one oriented frame. -/
theorem echo_eq (hU : Continuous U) (m : ℤ) : echo ν U (.axis k) (height up m) =
    form ν (face k up) (-m) (fun σ => (U σ).re) (fun σ => (U σ).re) +
      form ν (face k up) (-m) (fun σ => (U σ).im) (fun σ => (U σ).im) := by
  rw [echo, complex_split ν hU (complex_continuous hU _ _), form, form,
    face_mirror]

theorem face_side {S : Finset Site} {m : ℤ} (hS : (S : Set Site) ⊆ side k up m) (x : Site)
    (hx : x ∈ S) : -m ≤ (face k up).ht x := by
  have h := hS (Finset.mem_coe.mpr hx)
  rw [face_ht]
  cases up <;> simp only [side] at h <;> simp at h ⊢ <;> omega

theorem spread_act (μ : Window) (U : SpinConfiguration N → ℂ) (σ : SpinConfiguration N) :
    (spread μ U σ).re = act (AddMonoidAlgebra.ofCoeff μ) (fun σ => (U σ).re) σ ∧
      (spread μ U σ).im = act (AddMonoidAlgebra.ofCoeff μ) (fun σ => (U σ).im) σ := by
  rw [act_eq, act_eq, Finset.sum_apply, Finset.sum_apply, spread, Finsupp.sum, Complex.re_sum,
    Complex.im_sum]
  constructor <;> exact Finset.sum_congr rfl fun a _ => by
    simp [shift_apply]

/-- The inequality for a real observable. -/
theorem half_real (hr : IsReflectionPositiveState ν.toMeasure) {F : SpinConfiguration N → ℝ}
    {m : ℕ} (hF : Above (face k up) (-D) F) (hm : 1 ≤ m) (h3 : 3 * m ≤ r) (hD : 8 * r ≤ D) :
    let G := act (AddMonoidAlgebra.ofCoeff (mean k up m r)) F
    form ν (face k up) (-(2 * D)) F F ≤
      290 ^ 4 * form ν (face k up) (-(2 * D - 1)) G G := by
  intro G
  set n := face k up with hn
  set F₀ := shift (-(r • n.v)) F with hF₀
  have h0 : Above n (-(2 * D - 1)) F₀ := (hF.shift _).mono (by
    have h2 : r • (2:ℤ) = r * 2 := nsmul_eq_mul _ _
    rw [map_neg, map_nsmul, n.ht_v, h2]
    omega)
  have h1 : k + 1 ≠ k := by fin_cases k <;> decide
  have h2 : k + 2 ≠ k := by fin_cases k <;> decide
  have ht {i : Fin 3} (hi : i ≠ k) : n.ht (Pi.single i 1) = 0 := by
    rw [hn, face_ht]
    simp [hi.symm]
  have he : act (tau n.v ^ r) F₀ = F := by
    rw [hF₀, ← act_tau (-(r • n.v)), ← act_mul, ← tau_nsmul, ← tau_add, add_neg_cancel, tau_zero,
      map_one, one_apply_eq_self]
  have hG : act (even m n.v * fade m (Pi.single (k + 1) 1) * fade m (Pi.single (k + 2) 1)) F₀ = G := by
    rw [hF₀, ← act_tau, ← act_mul]
    exact congrArg (fun c => act c F) (mean_element k up m r).symm
  have ha := average hr (ht h1) (ht h2) (by norm_num : (0:ℝ) ≤ 144) (face_cone hr h1.symm up (.inl rfl) m)
    (face_cone hr h2.symm up (.inl rfl) m) hm h3 h0
  rw [he, hG] at ha
  have hG' : Above n (-(2 * D - 1)) G := by
    rw [← hG, act_mul, act_mul]
    have hf {i : Fin 3} (hi : i ≠ k) {H} (h : Above n (-(2 * D - 1)) H) :
        Above (N := N) n (-(2 * D - 1)) (act (fade m (Pi.single i 1)) H) :=
      ((IsBound.sum hr (Finset.range m) fun j _ =>
        ((IsBound.tau (ν := ν) hr (ht hi).ge).pow zero_le_one j).smul hr (ratio m ^ j)).smul hr _).above h
    exact even_above hr (hf h1 (hf h2 h0))
  have hF' : Above n (-(2 * D - 1)) F := by
    rw [← he]
    exact ((tau_bound hr n).pow zero_le_one r).above h0
  refine (form_mono hr hF' (by omega)).trans ?_
  rw [← size_sq hr hF', ← size_sq hr hG']
  refine (pow_le_pow_left₀ size_nonneg ha 2).trans (le_of_eq ?_)
  rw [mul_pow]
  norm_num

/-- plateau/spread.md (2) for every reflection positive state. -/
theorem spread_half (hr : IsReflectionPositiveState ν.toMeasure) : SpreadHalf ν := by
  intro κ
  refine ⟨290 ^ 4 + 4 * (5 * κ) ^ 3, by positivity, fun D r hr1 hD hκ k up => ?_⟩
  have hD0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hκ0 : (0:ℝ) ≤ 4 * (5 * κ) ^ 3 := by positivity
  have hlevel (S : Finset Site) (hS : (S : Set Site) ⊆ side k up D) (x) (hx : x ∈ S) :
      -(D:ℤ) ≤ (face k up).ht x := face_side hS x hx
  have hparts {U : SpinConfiguration N → ℂ} {S : Finset Site} (hU : Continuous U)
      (hd : DependsOn U (S : Set Site)) (hS : (S : Set Site) ⊆ side k up D) :
      Above (face k up) (-D) (fun σ => (U σ).re) ∧ Above (face k up) (-D) (fun σ => (U σ).im) :=
    ⟨⟨Complex.continuous_re.comp hU, S, fun σ τ h => congrArg Complex.re (hd h), hlevel S hS⟩,
      ⟨Complex.continuous_im.comp hU, S, fun σ τ h => congrArg Complex.im (hd h), hlevel S hS⟩⟩
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · refine ⟨Finsupp.single 0 1, ⟨Finsupp.single_nonneg.mpr zero_le_one, by simp, ?_⟩, fun x => ?_,
      fun U S hU hd hS => ?_⟩
    · intro x hx
      have := Finsupp.support_single_subset hx
      rw [Finset.mem_singleton.mp this]
      exact mem_box.mpr fun l => by simp
    · have h1 : (Finsupp.single (0 : Site) (1:ℝ)) x ≤ 1 := by
        classical
        rw [Finsupp.single_apply]
        split_ifs <;> norm_num
      refine h1.trans ((one_le_div (by positivity)).mpr ?_)
      have h2 : (D:ℝ) ≤ 5 * κ := by
        have : D ≤ 5 * κ := hκ.trans (by nlinarith)
        exact_mod_cast this
      have := pow_le_pow_left₀ hD0.le h2 3
      linarith
    · have h1 : spread (Finsupp.single 0 1) U = U := by
        funext σ
        simp [spread]
      obtain ⟨p1, p2⟩ := hparts hU hd hS
      rw [h1, echo_eq hU, echo_eq hU]
      have g1 := form_mono hr (p1.mono (show -(2 * (D:ℤ) - 1) ≤ -D by omega))
        (show -(2 * (D:ℤ)) ≤ -(2 * D - 1) by omega)
      have g2 := form_mono hr (p2.mono (show -(2 * (D:ℤ) - 1) ≤ -D by omega))
        (show -(2 * (D:ℤ)) ≤ -(2 * D - 1) by omega)
      have g3 := form_nonneg hr (p1.mono (show -(2 * (D:ℤ) - 1) ≤ -D by omega))
      have g4 := form_nonneg hr (p2.mono (show -(2 * (D:ℤ) - 1) ≤ -D by omega))
      nlinarith [mul_nonneg hκ0 (add_nonneg g3 g4)]
  · obtain ⟨m, hm, hm3, hrm⟩ : ∃ m, 1 ≤ m ∧ 3 * m ≤ r ∧ r ≤ 5 * m := ⟨r / 3, by omega, by omega, by omega⟩
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    refine ⟨mean k up m r, mean_source hm (by omega), fun x => (mean_le hm x).trans ?_,
      fun U S hU hd hS => ?_⟩
    · have h2 : (D:ℝ) ≤ 5 * κ * m := by
        have : D ≤ 5 * κ * m := hκ.trans (by nlinarith)
        exact_mod_cast this
      have h4 := pow_le_pow_left₀ hD0.le h2 3
      rw [mul_pow] at h4
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hm0 3]
    · obtain ⟨p1, p2⟩ := hparts hU hd hS
      have g1 := half_real hr p1 hm hm3 hD
      have g2 := half_real hr p2 hm hm3 hD
      have hs : Continuous (spread (mean k up m r) U) := by
        unfold spread
        exact continuous_finsetSum _ fun a _ => continuous_const.mul
          (hU.comp (continuous_pi fun x => continuous_apply (x + a)))
      rw [echo_eq hU, echo_eq hs]
      simp only [spread_act]
      have g3 := form_nonneg hr (p1.mono (show -(2 * (D:ℤ)) ≤ -D by omega))
      have g4 := form_nonneg hr (p2.mono (show -(2 * (D:ℤ)) ≤ -D by omega))
      dsimp only at g1 g2
      set X := form ν (face k up) (-(2 * D - 1))
        (act (AddMonoidAlgebra.ofCoeff (mean k up m r)) fun σ => (U σ).re)
        (act (AddMonoidAlgebra.ofCoeff (mean k up m r)) fun σ => (U σ).re)
      set Y := form ν (face k up) (-(2 * D - 1))
        (act (AddMonoidAlgebra.ofCoeff (mean k up m r)) fun σ => (U σ).im)
        (act (AddMonoidAlgebra.ofCoeff (mean k up m r)) fun σ => (U σ).im)
      have hX : 0 ≤ X := by linarith
      have hY : 0 ≤ Y := by linarith
      change _ ≤ (290 ^ 4 + 4 * (5 * (κ:ℝ)) ^ 3) * (X + Y)
      nlinarith [mul_nonneg hκ0 (add_nonneg hX hY)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
