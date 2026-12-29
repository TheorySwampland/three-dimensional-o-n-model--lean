module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label.Damage

/-! One separated tuple of later marks, exchanged at the weak leg. The pads sit
on the axis at the pad scale, so the unit of the pads is one axial value. The
centres are read at the separation scale, the auxiliary sites with one short
dipole, and the weak leg is left in the damaged state as a price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label

open NonGaussian Thermal.Length
open Bridge.Chain.Adaptive (weakPrice pad_ratio price_sum weakPrice_nonneg)
open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Relative.Weak Relative
open StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial boxDensity betaChi_pos)
open NearLeg (width)
open Qualification (amplitude)
open Critical (slidingConstant)


variable {ρ : ℝ}

theorem separate (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (m : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ τ : Band, let ν := XY.freeState τ
      ∀ {Λ : Finset Site} {r : ↥Λ → ℝ} (h0 : (0:Site) ∈ Λ)
      {X Y : List Site} {t : Site} {u : ↥Λ} {f : Site → Site} {ℓ j : ℕ},
      0 ≤ r → r ≤ 1 → Spaced (X++Y) t (D*ℓ) ℓ → X.length + Y.length = m →
      X.length = Y.length + 1 → 4 * 2^j ≤ ℓ → (∀ z ∈ X++Y, z ∈ Λ) → t ∈ Λ →
      (∀ z ∈ X, f z ∈ Λ ∧ ‖f z - z‖ = (2:ℝ)^j) →
      (∀ z ∈ X, axial ν (2^j) / 4 ≤ (Mark.state τ r h0).pair z (f z)) →
      (1/4:ℝ)^m * (Real.sqrt (r u) * (Mark.state τ r h0).read (Weak.source X Y u.val t) *
          axial ν (2^j)) ≤
        C * ((72 * amplitude ν (ℓ/4))^(m-1) * axial ν ℓ *
              (C * boxDensity ν (2^j) * width ν ρ j / axial ν (2^j)) +
            (72 * amplitude ν (ℓ/4))^(m-1) *
              (72 * amplitude ν (ℓ/4) * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ)) *
          weakPrice (Mark.state τ r h0) f X u.val (Real.sqrt (r u))
            (C * boxDensity ν (2^j) * width ν ρ j / axial ν (2^j)) := by
  obtain ⟨D₁,C₁,hD₁,hC₁,hmain⟩ := Label.full m
  obtain ⟨C₂,hC₂,haux⟩ := auxiliary_full hρ hρ' (D := D₁) (m := m) hC₁
  obtain ⟨Z,hZ1,hz⟩ := Ratio.control hρ hρ'
  have hδ : 0 < (1/4:ℝ)^m * small m := mul_pos (by positivity) (small_pos m)
  obtain ⟨B,hB,hdrop⟩ := Ratio.Window.drop (inv_pos.mpr hδ)
  have hsc := Critical.slidingConstant_pos
  let C := max (Z * slidingConstant) (Relative.Weak.overhead m * max C₁ C₂)
  have hCZ : Z * slidingConstant ≤ C := le_max_left _ _
  have hCO : Relative.Weak.overhead m * max C₁ C₂ ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le (mul_pos (by linarith only [hZ1]) hsc) hCZ
  refine ⟨D₁*B,C,Nat.mul_pos hD₁ hB,hCpos,?_⟩
  intro τ ν Λ r h0 X Y t u f ℓ j hr0 hr1 s hm hb hj hX ht hf hd
  have hν := Return.Active.band τ
  obtain ⟨hd₁,hF⟩ := hmain hν
  have hA := haux τ hd₁ hF
  have hZ := hz τ τ.property
  have hdrop := hdrop hν
  set J := Mark.state τ r h0
  set U := axial ν (2^j)
  set V := C * boxDensity ν (2^j) * width ν ρ j / axial ν (2^j)
  set W := 72 * amplitude ν (ℓ/4)
  have hU : 0 < U := hν.axial_pos _
  have hbd : 0 < boxDensity ν (2^j) := Ratio.Window.density_pos hν (by positivity)
  have hw := Ratio.Window.width_pos hν ρ j
  have hV : 0 < V := div_pos (mul_pos (mul_pos hCpos hbd) hw) hU
  have hVU : V * U = C * boxDensity ν (2^j) * width ν ρ j := div_mul_cancel₀ _ hU.ne'
  have hW : 0 ≤ W := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have h2j : (0:ℝ) < (2:ℝ)^j := by positivity
  have hjℓ : (4:ℝ) * (2:ℝ)^j ≤ ℓ := by exact_mod_cast hj
  have hs' : Spaced (X++Y) t (D₁*ℓ) ℓ :=
    spaced_mono s (Nat.mul_le_mul_right ℓ (Nat.le_mul_of_pos_right D₁ hB))
      (Nat.le_mul_of_pos_left ℓ hD₁)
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
  have hp : ∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ U := fun z hz y hy =>
    pair_far τ hr1 h0 (hX z (hXm z hz)) (hf y hy).1 (by push_cast; exact hfar z y hz hy)
  have hq : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair z y ≤ U := fun z hz y hy hne =>
    pair_far τ hr1 h0 (hX z (hXm z hz)) (hX y (hXm y hy)) (by
      rw [← dist_eq_norm]; push_cast
      linarith only [hdist z y hz hy hne,hDℓ,hjℓ,h2j])
  have hv : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, J.visit x (f y) (f z) ≤ V * U := by
    intro x hx y hy z hz
    refine (visit_far τ hr1 h0 (hZ j) (by linarith only [hZ1]) (hX x (hXm x hx)) (hf y hy).1
      (hf z hz).1 (by rw [norm_sub_rev]; exact hfar x y hx hy)
      (by rw [norm_sub_rev]; exact hfar x z hx hz)).trans ?_
    rw [hVU]
    gcongr
  have hsmall : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair (f z) (f y) ≤ (1/4:ℝ)^m * small m * U := by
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
    refine (pair_far τ hr1 h0 (hf z hz).1 (hf y hy).1 h1).trans ?_
    have := hdrop (2^j) (by positivity)
    rw [inv_mul_le_iff₀ hδ] at this
    simpa only [mul_comm B] using this
  have hnod : X.Nodup := (List.nodup_append.mp s.nodup).1
  have hlen : X.length ≤ m := by omega
  have hpad := pad_ratio (c := 1/4) (by norm_num) (by norm_num) hU hnod hlen
    (fun z hz => by linarith only [hd z hz]) hp hq hsmall
  have hc₁ : ∀ z ∈ X, J.read (Weak.source X Y z t) ≤ C₁ * W^(m-1) * axial ν ℓ := fun z hz =>
    (Mark.read_source_le τ hr1 h0 hX (hX z (hXm z hz)) ht).trans
      (Label.center hF hν hs' hm hb le_rfl hz)
  have hK : ∀ z ∈ X, J.read (Weak.source X Y (f z) t) ≤
      C₂ * W^(m-1) * (W * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ) := by
    intro z hz
    refine (Mark.read_source_le τ hr1 h0 hX (hf z hz).1 ht).trans ?_
    have he := hA ℓ j X Y z t (f z - z) hs' hm hb hz (le_of_eq (hf z hz).2.symm)
      (by rw [(hf z hz).2]; linarith only [h2j]) hj
    rwa [add_sub_cancel] at he
  have hP := price_sum (J := J) (f := f) (X := X) (Y := Y) (w := u.val) (t := t)
    (a := Real.sqrt (r u)) (m := m) (c := 1/4) (Real.sqrt_nonneg _) hU hV (by norm_num)
    (by norm_num)
    (mul_nonneg (mul_nonneg (by linarith only [hC₁]) (pow_nonneg hW _)) (hν.axial_nonneg ℓ))
    (mul_nonneg (mul_nonneg hC₂.le (pow_nonneg hW _)) (add_nonneg
      (mul_nonneg hW (hν.axial_nonneg _))
      (mul_nonneg hw.le (Ratio.Window.density_pos hν s.pos).le))) hlen hp hv hpad hc₁ hK
  refine hP.trans ?_
  have hwp := weakPrice_nonneg (J := J) (f := f) (X := X) (w := u.val) (Real.sqrt_nonneg (r u)) hV.le
  refine mul_le_mul_of_nonneg_right ?_ hwp
  have hm1 : Relative.Weak.overhead m * C₁ ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by unfold Relative.Weak.overhead; positivity)).trans hCO
  have hm2 : Relative.Weak.overhead m * C₂ ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by unfold Relative.Weak.overhead; positivity)).trans hCO
  have hA0 : 0 ≤ W^(m-1) * axial ν ℓ * V := by
    have := hν.axial_nonneg ℓ
    positivity
  have hB0 : 0 ≤ W^(m-1) * (W * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ) := by
    have := hν.axial_nonneg (2^j)
    have := (Ratio.Window.density_pos hν s.pos).le
    positivity
  calc Relative.Weak.overhead m *
        (C₁ * W^(m-1) * axial ν ℓ * V + C₂ * W^(m-1) * (W * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ))
      = Relative.Weak.overhead m * C₁ * (W^(m-1) * axial ν ℓ * V) +
          Relative.Weak.overhead m * C₂ * (W^(m-1) * (W * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ)) := by
        ring
    _ ≤ C * (W^(m-1) * axial ν ℓ * V) + C * (W^(m-1) * (W * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hm1 hA0) (mul_le_mul_of_nonneg_right hm2 hB0)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label
end
