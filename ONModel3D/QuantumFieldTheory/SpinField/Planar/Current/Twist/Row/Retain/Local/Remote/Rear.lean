module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Rear

/-! Exchange at the far endpoint with a finite tolerance. The lower
bound on the shifted centres and the local pair bound use the same
enlarged axial value, so the outside leg has its original price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian
open Bridge.Chain.Adaptive (split_price_ratio source_comm twin centre_centre shift_centre)
open Relative.Weak (State Spaced Offset small overhead Full)
open Dipole (corr)
open NearLeg (width width_pos)
open NearLeg.Mirror (tip)
open Qualification (amplitude amplitude_pos)
open Threshold (axial axial_pos boxDensity boxDensity_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : List Site}
  {w t z' : Site} {m D r : ℕ} {C ρ δ : ℝ}

theorem interior_exchange (hν : IsFreeBoundaryState betaChi ν) {J : State} {A : Finset Site}
    (h : Weak.Interior ν J A δ) (hs : Weak.Safe ν m r (72 * amplitude ν (r/4)) δ) (s : Spaced (X++Y) z' (D*r) r) (hm : X.length + Y.length = m)
    (hd : axial ν (D*r) ≤ small m * axial ν r) (hx : ∀ x ∈ X++Y, x ∈ A) (hf : ∀ x ∈ X, tip r 0 x ∈ A)
    {a H B₁ B₂ : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ x ∈ X, a * J.pair x w ≤ H)
    (hv : ∀ x ∈ X, ∀ y ∈ X, a * J.visit x w (tip r 0 y) ≤ 72 * amplitude ν (r/4) * H)
    (hsrc : ∀ x ∈ A, J.read (Relative.Weak.source X Y x t) ≤ 2 * corr ν (Relative.Weak.source X Y x t))
    (h₁ : ∀ x ∈ X, corr ν (Relative.Weak.source X Y x t) ≤ B₁)
    (h₂ : ∀ x ∈ X, corr ν (Relative.Weak.source X Y (tip r 0 x) t) ≤ B₂) :
    a * J.read (Relative.Weak.source X Y w t) * axial ν r ≤
      (2 * overhead m) * (B₁ * (72 * amplitude ν (r/4)) + B₂) * H := by
  have hp (x) (hy : x ∈ X) := hx x (List.mem_append_left Y hy)
  have ho (y : Site) (_ : y ∈ X) : Offset r y (tip r 0 y) := .inl rfl
  have hr := h.toStrong.receiver hν s hp hf ho ha le_rfl hH hw hv hs
  have hpad := h.support hν s (by omega) hp hf ho hd hs
  have key := split_price_ratio hr (c := 1) (Y := Y) (t := t) one_pos le_rfl
    (mul_nonneg zero_le_two hB₁) (mul_nonneg zero_le_two hB₂)
    (by omega : X.length ≤ m) (by rwa [one_mul])
    (fun x hx => (hsrc x (hp x hx)).trans (mul_le_mul_of_nonneg_left (h₁ x hx) zero_le_two))
    (fun x hx => (hsrc _ (hf x hx)).trans (mul_le_mul_of_nonneg_left (h₂ x hx) zero_le_two))
  rw [one_pow,one_mul] at key
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs.nonneg)
    (mul_nonneg ha (J.nonneg _))).trans (key.trans_eq ?_)
  ring

/-- The two readings of the far end which enter the exchange of the near end. -/
theorem rear (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (h2 : 2 ≤ m)
    (hC : 1 ≤ C) (hd : ∀ r : ℕ, 0 < r → axial ν (D*r) ≤ small m * axial ν r) (hg : Full ν m D C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (r i : ℕ) (X Y : List Site) (a₀ : Site) (J : State) (A : Finset Site),
      ∀ {δ : ℝ}, Weak.Interior ν J A δ → Weak.Safe ν m r (72 * amplitude ν (r/4)) δ →
      (∀ x ∈ A, ∀ y ∈ A, J.read (Relative.Weak.source X Y x y) ≤ 2 * corr ν (Relative.Weak.source X Y x y)) → Spaced (X++Y) a₀ (D*r) r → X.length + Y.length = m → X.length = Y.length+1 →
      (∀ x ∈ X++Y, x ∈ A) → (∀ x ∈ X, tip r 0 x ∈ A) → 4*2^i ≤ r → ∀ a H : ℝ, 0 ≤ a → 0 ≤ H →
      (∀ x ∈ X, a * J.pair x a₀ ≤ H) →
      (∀ x ∈ X, ∀ y ∈ X, a * J.visit x a₀ (tip r 0 y) ≤ 72 * amplitude ν (r/4) * H) →
      (∀ z ∈ X, a * J.read (Relative.Weak.source X Y z a₀) ≤
        C' * (72 * amplitude ν (r/4) / axial ν r + 1) * (H / axial ν r) *
          ((72 * amplitude ν (r/4))^(m-1) * axial ν r)) ∧
      ∀ z ∈ X, ∀ e : Site, ‖e‖ = (2:ℝ)^i → z+e ∈ A → a * J.read (Relative.Weak.source X Y (z+e) a₀) ≤
        C' * (72 * amplitude ν (r/4) / axial ν r + 1) * (H / axial ν r) *
          ((72 * amplitude ν (r/4))^(m-1) *
            (72 * amplitude ν (r/4) * axial ν (2^i) + width ν ρ i * boxDensity ν r)) := by
  obtain ⟨C₁,hC₁,htw⟩ := twin hν hρ hρ' h2 hC hd hg
  have ho : 0 ≤ (2 * overhead m) := by unfold overhead; positivity
  refine ⟨((2 * overhead m) + 1) * (2*C + 2*C₁),by positivity,?_⟩
  intro r i X Y a₀ J A δ hJ hsafe hsrc s hm hb hXA htA hi a H ha hH hw hv
  have hr₀ := s.pos
  have hA := amplitude_pos hν (r/4)
  have hwi := width_pos hν ρ i
  have hb₀ := boxDensity_pos hν hr₀
  have hax := axial_pos hν (2^i)
  have hgr := axial_pos hν r
  have hp (y) (hy : y ∈ X) := List.mem_append_left Y hy
  set V := 72 * amplitude ν (r/4) with hV
  have hV₀ : 0 < V := by positivity
  set G := axial ν r
  set P := V * axial ν (2^i) + width ν ρ i * boxDensity ν r
  have hP : 0 ≤ P := by positivity
  have hq : 0 ≤ V/G := by positivity
  have pm : V^(m-1) = V^(m-2)*V := by rw [← pow_succ]; congr 1; omega
  constructor
  · intro z hz
    have key := interior_exchange (w := a₀) (t := z) (a := a) (H := H)
      (B₁ := C * (V^(m-1) + V^(m-2)*G)) (B₂ := C * V^(m-1) * G) hν hJ hsafe s hm (hd r hr₀) hXA htA ha hH
      (by positivity) (by positivity) hw hv
      (fun y hy => hsrc y hy _ (hXA z (hp z hz)))
      (fun _ hy => centre_centre hν hg s hm hb hC hz hy)
      (fun _ hy => shift_centre hν hg s hm hb hz hy)
    rw [source_comm] at key
    refine ((le_div_iff₀ hgr).mpr key).trans ?_
    have e₁ : (2 * overhead m) * (C * (V^(m-1) + V^(m-2)*G) * V + C * V^(m-1) * G) * H / G =
        (2 * overhead m) * C * (V/G + 2) * (H/G) * (V^(m-1) * G) := by
      rw [pm]
      field_simp
      ring
    rw [e₁]
    calc _ ≤ ((2 * overhead m) + 1) * (C * (2*(V/G + 1))) * (H/G) * (V^(m-1) * G) := by
          rw [mul_assoc ((2 * overhead m))]
          gcongr <;> linarith
      _ ≤ ((2 * overhead m) + 1) * ((2*C + 2*C₁) * (V/G + 1)) * (H/G) * (V^(m-1) * G) := by
          have : C * (2*(V/G + 1)) ≤ (2*C + 2*C₁) * (V/G + 1) := by
            nlinarith [mul_nonneg hC₁.le (by linarith : 0 ≤ V/G + 1)]
          gcongr
      _ = _ := by ring
  · intro z hz e he hzA
    have key := interior_exchange (w := a₀) (t := z+e) (a := a) (H := H)
      (B₁ := C₁ * (V/G + 1) * V^(m-2) * P) (B₂ := C₁ * V^(m-1) * P) hν hJ hsafe s hm (hd r hr₀) hXA htA ha hH
      (by positivity) (by positivity) hw hv
      (fun y hy => hsrc y hy _ hzA)
      (fun y hy => by
        rw [source_comm]
        have h₁ := (htw r i X Y a₀ z e s hm hb hz he hi y hy).1
        rw [show C₁ * (V/G + 1) * G * V^(m-2) * P = C₁ * (V/G + 1) * V^(m-2) * P * G by ring] at h₁
        exact le_of_mul_le_mul_right h₁ hgr)
      (fun y hy => by
        rw [source_comm]
        exact (htw r i X Y a₀ z e s hm hb hz he hi y hy).2)
    rw [source_comm] at key
    refine ((le_div_iff₀ hgr).mpr key).trans ?_
    have e₁ : (2 * overhead m) * (C₁ * (V/G + 1) * V^(m-2) * P * V + C₁ * V^(m-1) * P) * H / G =
        (2 * overhead m) * C₁ * (V/G + 2) * (H/G) * (V^(m-1) * P) := by
      rw [pm]
      field_simp
      ring
    rw [e₁]
    calc _ ≤ ((2 * overhead m) + 1) * (C₁ * (2*(V/G + 1))) * (H/G) * (V^(m-1) * P) := by
          rw [mul_assoc ((2 * overhead m))]
          gcongr <;> linarith
      _ ≤ ((2 * overhead m) + 1) * ((2*C + 2*C₁) * (V/G + 1)) * (H/G) * (V^(m-1) * P) := by
          have : C₁ * (2*(V/G + 1)) ≤ (2*C + 2*C₁) * (V/G + 1) := by
            nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ C) (by linarith : 0 ≤ V/G + 1)]
          gcongr
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
