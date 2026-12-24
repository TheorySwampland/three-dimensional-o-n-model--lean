module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactSpin
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactPair

/-! The mean of a curl current, a second current and a product of distant fields,
minus the product of the means, is a pair form on the region without the distant
fields. The Ward identity gives zero for a gradient in the second slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m) {n : ℕ}

/-- One component of a vector test. -/
def component (i : Fin 3) : RealTest →ₗ[ℝ] Fin 3 → RealTest :=
  LinearMap.single ℝ (fun _ : Fin 3 => RealTest) i

theorem component_apply (i : Fin 3) (f : RealTest) : component i f = Pi.single i f := rfl

/-- The connected mean of two currents and a fixed observable. -/
def currentForm (w : 𝒜) (i j : Fin 3) : RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ :=
  S.pairMean (curlSlot i) (cur ∘ₗ component j) w -
    (κ * S.mean w) • dotForm.compl₁₂ (curlLinear ∘ₗ component i) (component j)

theorem currentForm_apply (w : 𝒜) (i j : Fin 3) (f g : RealTest) :
    S.currentForm w i j f g =
      S.mean (S.field (cur (curl (Pi.single i f))) * S.field (cur (Pi.single j g)) * w) -
        κ * S.mean w * dot (curl (Pi.single i f)) (Pi.single j g) := rfl

theorem exists_current_connected (w : 𝒜) : ∃ D : ℝ, 0 < D ∧ ∀ u v : Fin 3 → RealTest,
    Compact u → Compact v → |S.mean (S.field (cur u) * S.field (cur v) * w) -
      κ * S.mean w * dot u v| ≤ D * (Real.sqrt (dot u u) * Real.sqrt (dot v v)) := by
  obtain ⟨D,hD,H⟩ := S.exists_current_pair w
  refine ⟨D + |κ * S.mean w|,by positivity,fun u v hu hv => ?_⟩
  have h1 : |dot u v| ≤ Real.sqrt (dot u u) * Real.sqrt (dot v v) := by
    rw [← Real.sqrt_mul (dot_self_nonneg u)]
    exact Real.abs_le_sqrt (dot_sq_le u v)
  refine (abs_sub _ _).trans ?_
  rw [add_mul, ← mul_assoc D, abs_mul (κ * S.mean w)]
  exact add_le_add (H u v hu hv) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))

theorem sum_single_derivative (g : RealTest) :
    ∑ j, (Pi.single j (axisDerivative j g) : Fin 3 → RealTest) = grad g :=
  Finset.univ_sum_single (grad g)

theorem variation_zero {g : RealTest} {v : Test}
    (hd : ∀ a, Disjoint (tsupport (⇑g)) (tsupport (⇑(v a)))) : variation c m g v = 0 := by
  have h (p q : RealTest) (hpq : Disjoint (tsupport (⇑p)) (tsupport (⇑q))) (y : Point 2) :
      p y * q y = 0 := by
    by_contra hne
    exact Set.disjoint_left.mp hpq (subset_tsupport _ (left_ne_zero_of_mul hne))
      (subset_tsupport _ (right_ne_zero_of_mul hne))
  have h1 : dot (grad g) (fun i => v (some i)) = 0 := dot_zero_of_disjoint fun i y =>
    h _ _ ((hd (some i)).mono_left (tsupport_axisDerivative_subset i g)) y
  rw [variation, h1]
  simp only [h g _ (hd none), integral_zero, mul_zero, add_zero]

/-- A gradient in the second slot, with all other tests away from it. -/
theorem mean_gradient_zero {h : Fin 3 → RealTest} (hh : Compact h) {g : RealTest}
    (hg : HasCompactSupport (⇑g)) {v : Fin n → Test} (hv : ∀ i, Compact (v i))
    (hd : ∀ i a, Disjoint (tsupport (⇑g)) (tsupport (⇑(v i a)))) :
    S.mean (S.field (cur (curl h)) * S.field (cur (grad g)) * ∏ i, S.field (v i)) = 0 := by
  have h1 := S.ward g hg Finset.univ (Fin.cons (cur (curl h)) v : Fin (n+1) → Test)
    (Fin.cases (compact_cur (compact_curl hh)) hv)
  rw [Fin.prod_univ_succ, Finset.sum_eq_zero fun i _ => ?_] at h1
  · rw [mul_comm (S.field (cur (curl h))), mul_assoc]
    exact h1
  · refine mul_eq_zero_of_left ?_ _
    refine Fin.cases ?_ (fun k => variation_zero (hd k)) i
    change c * dot (grad g) (curl h) + m * ∫ y, g y * (0 : RealTest) y = 0
    simp [dot_grad_curl]

theorem isPairForm {v : Fin n → Test} (hv : ∀ i, Compact (v i)) {U : Set (Point 2)}
    (hU : IsOpen U) (hd : ∀ i a, Disjoint U (tsupport (⇑(v i a)))) :
    IsPairForm (S.currentForm (∏ i, S.field (v i))) U where
  isOpen := hU
  separated i j f g hf hg hfu _ hfg := by
    have hs (k l : Fin 3) := hfg.mono (tsupport_vector_single i k f)
      (tsupport_vector_single j l g)
    rw [currentForm_apply, S.separated_pair (compact_single i hf)
      (compact_cur (compact_single j hg)) hv ?_
      (fun k a l => (hd k a).mono_left ((tsupport_vector_single i l f).trans hfu)), dot_zero_of_disjoint,
      mul_zero, sub_zero]
    · intro k y
      have h1 : tsupport (⇑(curl (Pi.single i f) k)) ⊆ tsupport (⇑f) :=
        (isSlot_curl i).tsupport_subset f (some k)
      by_contra hne
      exact Set.disjoint_left.mp hfg (h1 (subset_tsupport _ (left_ne_zero_of_mul hne)))
        (tsupport_vector_single j k g (subset_tsupport _ (right_ne_zero_of_mul hne)))
    · intro a k
      cases a with
      | none => exact (hs k k).mono_right (closure_mono fun y hy => (hy rfl).elim)
      | some l => exact hs k l
  left j g ψ := by
    simp only [← LinearMap.sum_apply]
    have h1 : ∑ i, curl (Pi.single i (axisDerivative i g)) = 0 := by
      have h2 := map_sum curlLinear (fun i => (Pi.single i (axisDerivative i g) : Fin 3 → RealTest))
        Finset.univ
      rw [sum_single_derivative, curlLinear_apply, curl_grad] at h2
      exact h2.symm
    simp only [LinearMap.sum_apply, currentForm_apply]
    rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum,
      ← map_sum, h1, ← Finset.mul_sum]
    simp only [← dotForm_apply]
    rw [← LinearMap.sum_apply, ← map_sum, h1]
    simp
  right i f g hf hg hfu hgu := by
    simp only [currentForm_apply]
    rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
      ← map_sum, sum_single_derivative, ← Finset.mul_sum]
    simp only [← dotForm_apply]
    rw [← map_sum, sum_single_derivative, dotForm_apply, dot_comm, dot_grad_curl,
      S.mean_gradient_zero (compact_single i hf) hg hv fun k a => (hd k a).mono_left hgu]
    simp
  bound a i j := by
    obtain ⟨D,hD,H⟩ := S.exists_current_connected (∏ i, S.field (v i))
    refine ⟨D * 67,by positivity,fun x r M L hr hM hL f g h1 h2 h3 h4 => ?_⟩
    have hc {p : RealTest} (hp : ∀ y, r < ‖y - x‖ → p y = 0) (k : Fin 3) :
        Compact (Pi.single k p : Fin 3 → RealTest) := compact_single k (compact_of_ball hp)
    have hz {p : RealTest} (hp : ∀ y, r < ‖y - x‖ → p y = 0) := centered_zero a (x a) hp
    have e1 := H _ _ (compact_curl (hc (hz h3) i)) (hc h4 j)
    have e2 := H _ _ (compact_curl (hc h3 i)) (hc (hz h4) j)
    have h0 : 0 ≤ (r^5 * M * L)^2 := sq_nonneg _
    have b1 := sqrt_mul_sqrt_le (dot_self_nonneg (curl (Pi.single i (centered a (x a) f))))
      (b := dot (Pi.single j g) (Pi.single j g)) (c := 51 * (r^5 * M * L)) (by positivity) (by
        refine (mul_le_mul (dot_curl_centered_le hr i a h1 h3) (dot_single_le hr j h2 h4)
          (dot_self_nonneg _) (by positivity)).trans ?_
        nlinarith only [h0])
    have b2 := sqrt_mul_sqrt_le (dot_self_nonneg (curl (Pi.single i f)))
      (b := dot (Pi.single j (centered a (x a) g)) (Pi.single j (centered a (x a) g)))
      (c := 16 * (r^5 * M * L)) (by positivity) (by
        refine (mul_le_mul (dot_curl_le hr i h1 h3) (dot_single_centered_le hr j a h2 h4)
          (dot_self_nonneg _) (by positivity)).trans ?_
        nlinarith only [h0])
    refine (abs_sub _ _).trans ((add_le_add (e1.trans (mul_le_mul_of_nonneg_left b1 hD.le))
      (e2.trans (mul_le_mul_of_nonneg_left b2 hD.le))).trans_eq ?_)
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System
end
