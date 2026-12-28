module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Price

/-!
# Exchanging a separated word on a finite chart

Pair and visit comparisons can lose a factor of two on the intact
panel. Taking twice the axial unit and a pad ratio of one eighth
absorbs both losses in constants independent of the scale.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Adaptive (density_far norm_far weakPrice weakPrice_nonneg pad_ratio price_sum)
open Relative.Probe (frame)
open Relative.Weak (Spaced small small_pos)
open Threshold (axial boxDensity)
open NearLeg (width)
open Qualification (amplitude)
open Critical (slidingConstant)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

section
variable {S : Arrival} {v j : ℕ} {r : S.I → ℝ} {x y z : Site}

theorem pair_far (hν : IsFreeBoundaryState betaChi ν) (hc : Comparable ν S v)
    (hr : r ≤ S.q) (hx : x ∈ frame S.o v) (hy : y ∈ frame S.o v)
    {n : ℕ} (h : (n:ℝ) ≤ ‖x - y‖) :
    (state S r).pair x y ≤ 2 * axial ν n :=
  (hc.pair hr _ hx _ hy).trans
    (mul_le_mul_of_nonneg_left (Threshold.twoPoint_le_axial_of_norm hν h) zero_le_two)

theorem visit_far (hν : IsFreeBoundaryState betaChi ν) (hc : Comparable ν S v)
    (hr : r ≤ S.q) {Z : ℝ} (hZ : NearLeg.Control ν ρ j Z) (hZ' : 0 ≤ Z)
    (hx : x ∈ frame S.o v) (hy : y ∈ frame S.o v) (hz : z ∈ frame S.o v)
    (h₁ : (2:ℝ)^j ≤ ‖y - x‖) (h₂ : (2:ℝ)^j ≤ ‖z - x‖) :
    (state S r).visit x y z ≤ 2 * (Z * slidingConstant * boxDensity ν (2^j) * width ν ρ j) := by
  refine (hc.visit hr _ hx _ hy _ hz).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [NearLeg.Mirror.center hν]
  refine (hZ _ _ h₁ h₂).trans ?_
  have hd : boxDensity ν (Charge.Tail.radius (z-x)) ≤ slidingConstant * boxDensity ν (2^j) := by
    refine density_far hν (by positivity) ?_
    have h₃ : ((2^j : ℕ) : ℝ) ≤ (Charge.Tail.radius (z-x) : ℝ) := by
      rw [Charge.Tail.radius_sub,dist_eq_norm]
      exact_mod_cast h₂
    exact_mod_cast h₃
  have hw := (NearLeg.width_pos hν ρ j).le
  calc Z * boxDensity ν (Charge.Tail.radius (z-x)) * width ν ρ j
      ≤ Z * (slidingConstant * boxDensity ν (2^j)) * width ν ρ j := by gcongr
    _ = _ := by ring

end

theorem separate_of (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (m : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧ ∀ {D₁ : ℕ}, 0 < D₁ → ∀ {S : Arrival} {v : ℕ} {r : S.I → ℝ}
      (_ : Comparable ν S v) {X Y : List Site} {t : Site} {u : S.I} {f : Site → Site} {ℓ j : ℕ} {e : ℝ},
      0 ≤ e → (∀ z ∈ X, (state S r).read (Relative.Weak.source X Y z t) ≤
        e * ((72 * amplitude ν (ℓ/4))^(m-1) * axial ν ℓ)) →
      (∀ z ∈ X, (state S r).read (Relative.Weak.source X Y (f z) t) ≤ e * ((72 * amplitude ν (ℓ/4))^(m-1) *
        (72 * amplitude ν (ℓ/4) * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ))) →
      r ≤ S.q → Spaced (X++Y) t (D₁*B*ℓ) ℓ → X.length + Y.length = m →
      X.length = Y.length + 1 → 4 * 2^j ≤ ℓ → (∀ z ∈ X++Y, z ∈ frame S.o v) →
      (∀ z ∈ X, f z ∈ frame S.o v ∧ ‖f z - z‖ = (2:ℝ)^j) →
      (∀ z ∈ X, axial ν (2^j) / 4 ≤ (state S r).pair z (f z)) →
      (1/4:ℝ)^m * (Real.sqrt (r u) * (state S r).read (Relative.Weak.source X Y (S.loc u) t) *
          axial ν (2^j)) ≤
        e * (C * ((72 * amplitude ν (ℓ/4))^(m-1) * axial ν ℓ *
              (C * boxDensity ν (2^j) * width ν ρ j / axial ν (2^j)) +
            (72 * amplitude ν (ℓ/4))^(m-1) *
              (72 * amplitude ν (ℓ/4) * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ)) *
          weakPrice (state S r) f X (S.loc u) (Real.sqrt (r u))
            (C * boxDensity ν (2^j) * width ν ρ j / axial ν (2^j))) := by
  obtain ⟨Z,hZ1,hZ⟩ := NearLeg.control hν hρ hρ'
  have hδ : 0 < (1/8:ℝ)^m * small m := mul_pos (by positivity) (small_pos m)
  obtain ⟨B,hB,hdrop⟩ := Qualification.fixed_axial_drop hν (inv_pos.mpr hδ)
  have hsc := Critical.slidingConstant_pos
  let C := max (Z * slidingConstant) ((2:ℝ)^m/2 * Relative.Weak.overhead m)
  have hCZ : Z * slidingConstant ≤ C := le_max_left _ _
  have hCO : (2:ℝ)^m/2 * Relative.Weak.overhead m ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le (mul_pos (by linarith only [hZ1]) hsc) hCZ
  refine ⟨B,C,hB,hCpos,?_⟩
  intro D₁ hD₁ S v r hc X Y t u f ℓ j e₀ he₀ hc₁ hK hrq s hm hb hj hX hf hd
  set J := state S r
  set U := axial ν (2^j)
  set V := C * boxDensity ν (2^j) * width ν ρ j / axial ν (2^j)
  set W := 72 * amplitude ν (ℓ/4)
  have hU : 0 < U := Threshold.axial_pos hν _
  have hbd : 0 < boxDensity ν (2^j) := Threshold.boxDensity_pos hν (by positivity)
  have hw := NearLeg.width_pos hν ρ j
  have hV : 0 < V := div_pos (mul_pos (mul_pos hCpos hbd) hw) hU
  have hVU : V * U = C * boxDensity ν (2^j) * width ν ρ j := div_mul_cancel₀ _ hU.ne'
  have hW : 0 ≤ W := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have h2j : (0:ℝ) < (2:ℝ)^j := by positivity
  have hjℓ : (4:ℝ) * (2:ℝ)^j ≤ ℓ := by exact_mod_cast hj
  have hXm (z : Site) (hz : z ∈ X) : z ∈ X++Y := List.mem_append_left Y hz
  have hdist (z y : Site) (hz : z ∈ X) (hy : y ∈ X) (hne : z ≠ y) :
      ((D₁*B*ℓ:ℕ):ℝ) + 2*ℓ ≤ dist z y := by
    have := s.apart (hXm z hz) (hXm y hy) hne
    unfold Dipole.Label.Far at this
    push_cast at this ⊢
    linarith only [this]
  have hDℓ : (ℓ:ℝ) ≤ ((D₁*B*ℓ:ℕ):ℝ) := by
    have : ℓ ≤ D₁*B*ℓ := Nat.le_mul_of_pos_left ℓ (Nat.mul_pos hD₁ hB)
    exact_mod_cast this
  have hBℓ : ((B:ℝ) * (2:ℝ)^j) ≤ ((D₁*B*ℓ:ℕ):ℝ) := by
    have h1 : (B:ℝ) * (2:ℝ)^j ≤ B * ℓ :=
      mul_le_mul_of_nonneg_left (by linarith only [hjℓ,h2j]) (Nat.cast_nonneg _)
    have h2 : (B:ℝ) * ℓ ≤ ((D₁*B*ℓ:ℕ):ℝ) := by
      push_cast
      have h3 : (1:ℝ) ≤ D₁ := by exact_mod_cast hD₁
      have hBl : 0 ≤ (B:ℝ) * ℓ := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) hBl]
    linarith only [h1,h2]
  have hfar (z y : Site) (hz : z ∈ X) (hy : y ∈ X) : (2:ℝ)^j ≤ ‖z - f y‖ := by
    by_cases hzy : z = y
    · subst hzy
      rw [norm_sub_rev,(hf z hz).2]
    · have h := norm_far (j := j) (a := z) (b := y) (c := f y) (n := (2:ℝ)^j)
        (by linarith only [hdist z y hz hy hzy,hDℓ,hjℓ,h2j]) (hf y hy).2.le
      linarith only [h,h2j]
  have hp : ∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ 2*U := fun z hz y hy =>
    pair_far hν hc hrq (hX z (hXm z hz)) (hf y hy).1 (by push_cast; exact hfar z y hz hy)
  have hq : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair z y ≤ 2*U := fun z hz y hy hne =>
    pair_far hν hc hrq (hX z (hXm z hz)) (hX y (hXm y hy)) (by
      rw [← dist_eq_norm]; push_cast
      linarith only [hdist z y hz hy hne,hDℓ,hjℓ,h2j])
  have hv : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, J.visit x (f y) (f z) ≤ V * (2*U) := by
    intro x hx y hy z hz
    refine (visit_far hν hc hrq (hZ j) (by linarith only [hZ1]) (hX x (hXm x hx)) (hf y hy).1
      (hf z hz).1 (by rw [norm_sub_rev]; exact hfar x y hx hy)
      (by rw [norm_sub_rev]; exact hfar x z hx hz)).trans ?_
    rw [mul_left_comm V, hVU]
    gcongr
  have hsmall : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair (f z) (f y) ≤ (1/8:ℝ)^m * small m * (2*U) := by
    intro z hz y hy hne
    have h1 : ((B*2^j : ℕ):ℝ) ≤ ‖f z - f y‖ := by
      have hd' := hdist z y hz hy hne
      have e1 := norm_add_le (f z - f y) (f y - y)
      have e2 := norm_add_le (z - f z) (f z - y)
      rw [sub_add_sub_cancel] at e1 e2
      rw [← dist_eq_norm] at e2
      rw [norm_sub_rev] at e2
      push_cast
      linarith only [hd',e1,e2,(hf z hz).2,(hf y hy).2,hBℓ,hjℓ,h2j]
    refine (pair_far hν hc hrq (hf z hz).1 (hf y hy).1 h1).trans ?_
    have := hdrop (2^j) (by positivity)
    rw [inv_mul_le_iff₀ hδ] at this
    rw [mul_left_comm _ 2]
    exact mul_le_mul_of_nonneg_left (by simpa only [U,mul_comm B] using this) zero_le_two
  have hnod : X.Nodup := (List.nodup_append.mp s.nodup).1
  have hlen : X.length ≤ m := by omega
  have hpad := pad_ratio (c := 1/8) (by norm_num) (by norm_num) (show 0 < 2*U by positivity) hnod hlen
    (fun z hz => by linarith only [hd z hz]) hp hq hsmall
  have hg := Threshold.axial_nonneg hν ℓ
  have hgj := Threshold.axial_nonneg hν (2^j)
  have hbl := (Threshold.boxDensity_pos hν s.pos).le
  have hP := price_sum (J := J) (f := f) (X := X) (Y := Y) (w := (S.loc u)) (t := t)
    (a := Real.sqrt (r u)) (m := m) (c := 1/8) (Real.sqrt_nonneg _) (show 0 < 2*U by positivity) hV (by norm_num)
    (by norm_num) (by positivity) (by positivity) hlen hp hv hpad hc₁ hK
  have hwp := weakPrice_nonneg (J := J) (f := f) (X := X) (w := S.loc u)
    (Real.sqrt_nonneg (r u)) hV.le
  have hO : 0 ≤ Relative.Weak.overhead m := by unfold Relative.Weak.overhead; positivity
  have hA0 : 0 ≤ W^(m-1) * axial ν ℓ * V + W^(m-1) *
      (W * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ) := by positivity
  calc
    _ = ((2:ℝ)^m / 2) * ((1/8:ℝ)^m *
        (Real.sqrt (r u) * J.read (Relative.Weak.source X Y (S.loc u) t) * (2*U))) := by
      rw [show (1/4:ℝ) = 2 * (1/8) by norm_num, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (2:ℝ)^m / 2)
    _ = e₀ * (((2:ℝ)^m/2 * Relative.Weak.overhead m) *
        (W^(m-1) * axial ν ℓ * V + W^(m-1) * (W * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ)) *
        weakPrice J f X (S.loc u) (Real.sqrt (r u)) V) := by ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
