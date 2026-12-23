module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.DoubleBound

/-! The marked words that occur on one ordinary chain are bounded in natural units. In the word with two equal doubles, both doubles may coincide and both legs may coincide. Only the two clusters of opposite sign are kept apart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic.Limit (Joint)
open Dipole (corr_nonneg)
open Qualification (amplitude amplitude_pos)
open scoped Topology
variable {ι : Type} {f : Filter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {η t c K : ℝ} {n L : ℕ} {F : Critical.Spacing → SpinConfiguration 2 → Field 2} {y y' x a b d : Site}

/-- One double of each sign: the only singular term is the pair function of the two opposite legs. -/
theorem Unitary.mixed_le (h : Unitary ν n L t c K) (hν : IsFreeBoundaryState betaChi ν) (hc : 0 < c) (hK : 0 < K)
    (hy : y ∈ box (L*2^n)) (hx : x ∈ box (L*2^n)) (ha : a ∈ box (L*2^n)) (hb : b ∈ box (L*2^n))
    (h₁ : t*(2:ℝ)^n ≤ dist y x) (h₂ : t*(2:ℝ)^n ≤ dist b y) (h₃ : t*(2:ℝ)^n ≤ dist a x) :
    mixed ν y x a b ≤ (K^2+K^3)/c * (amplitude ν (2^n)^2 * (axial ν (2^n) + twoPoint ν (a-b))) := by
  have hA := Threshold.axial_pos hν (2^n)
  have hB := amplitude_pos hν (2^n)
  have hp (z : Site) : 0 < twoPoint ν z := Harmonic.Pair.positive hν .magnetic z
  have h₀ : 0 ≤ mixed ν y x a b := corr_nonneg hν _
  have e₁ : crossed ν y a x b ≤ K*axial ν (2^n)*twoPoint ν (a-b)+K*axial ν (2^n)*(K*axial ν (2^n)) :=
    (crossed_upper hν y a x b).trans (add_le_add (mul_le_mul_of_nonneg_right (h.high _ _ h₁) (hp _).le)
      (mul_le_mul (h.high _ _ (h₂.trans_eq (dist_comm _ _))) (h.high _ _ h₃) (hp _).le (by positivity)))
  have e₂ := mul_le_mul (h.cap _ _ h₁) e₁ (crossed_nonneg hν _ _ _ _) (by positivity)
  have e₃ := mul_le_mul (h.vertex _ hx _ hb _ hy (h₁.trans_eq (dist_comm _ _)) h₂) (h.vertex _ hy _ ha _ hx h₁ h₃)
    (vertex_nonneg hν _ _ _) (by positivity)
  have e₄ := (mul_le_mul_of_nonneg_left (h.low _ hy _ hx) h₀).trans
    ((mixed_exchange hν y x a b).trans (add_le_add e₂ e₃))
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  refine le_of_mul_le_mul_right ?_ hA
  have h₅ : 0 ≤ K^3*(amplitude ν (2^n)^2*axial ν (2^n)*twoPoint ν (a-b)) := by
    have := (hp (a-b)).le
    positivity
  linarith only [e₄,h₅]

/-- Two clusters at a positive distance: y and y' in one, x, b and d in the other. -/
theorem Unitary.triple_le (h : Unitary ν n L t c K) (hν : IsFreeBoundaryState betaChi ν) (hc : 0 < c) (hK : 0 < K)
    (hy : y ∈ box (L*2^n)) (hy' : y' ∈ box (L*2^n)) (hx : x ∈ box (L*2^n)) (hb : b ∈ box (L*2^n))
    (hd : d ∈ box (L*2^n)) (hs : ∀ z ∈ [x,b,d], t*(2:ℝ)^n ≤ dist y z ∧ t*(2:ℝ)^n ≤ dist y' z) :
    triple ν y y' x b d ≤ 4*K^3*(2*K+1)/c^2 * (amplitude ν (2^n)^3 * axial ν (2^n)) := by
  wlog hle : crossed ν y y' x b ≤ crossed ν y y' x d generalizing b d
  · have hz := this hd hb (fun z hz => hs z (by simp only [List.mem_cons] at hz ⊢; tauto)) (le_of_not_ge hle)
    have he : triple ν y y' x b d = triple ν y y' x d b := by
      rw [triple,triple,mul_right_comm]
    rwa [he]
  let X := axial ν (2^n)
  let B := amplitude ν (2^n)
  have hX : 0 < X := Threshold.axial_pos hν (2^n)
  have hB : 0 < B := amplitude_pos hν (2^n)
  have hp (z : Site) : 0 < twoPoint ν z := Harmonic.Pair.positive hν .magnetic z
  have hv := fun a b x => vertex_nonneg hν a b x
  let g := crossed ν y y' x d
  let w := Lattice.vertex ν y y' x
  have hg : 0 < g := crossed_pos hν y y' x d
  have hw : 0 ≤ w := hv _ _ _
  obtain ⟨x₁,x₂⟩ := hs x (by simp)
  obtain ⟨b₁,b₂⟩ := hs b (by simp)
  obtain ⟨d₁,d₂⟩ := hs d (by simp)
  have hg' : g ≤ 2*K^2*X^2 := by
    refine (crossed_upper hν y y' x d).trans ((add_le_add
      (mul_le_mul (h.high _ _ x₁) (h.high _ _ d₂) (hp _).le (by positivity))
      (mul_le_mul (h.high _ _ d₁) (h.high _ _ x₂) (hp _).le (by positivity))).trans_eq ?_)
    ring
  have hw' : w ≤ K*(X*B) := h.vertex _ hy _ hy' _ hx x₁ x₂
  have near {u u' : Site} (hu : u ∈ box (L*2^n)) (ux : t*(2:ℝ)^n ≤ dist u x) (ud : t*(2:ℝ)^n ≤ dist u d)
      (e₁ : crossed ν u u' x d = g) (e₂ : Lattice.vertex ν u u' x = w) :
      loaded ν u u' x x d*(c*X) ≤ K*B^2*g+K*(X*B)*w := by
    have h₁ := loaded_exchange hν u u' x x d
    rw [vertex_double hν,crossed_meet,e₁,e₂] at h₁
    exact (mul_le_mul_of_nonneg_left (h.low _ hu _ hx) (corr_nonneg hν _)).trans (h₁.trans (add_le_add
      (mul_le_mul_of_nonneg_right (h.cap _ _ ux) hg.le) (mul_le_mul_of_nonneg_right (h.vertex _ hx _ hd _ hu
        (ux.trans_eq (dist_comm _ _)) (ud.trans_eq (dist_comm _ _))) hw)))
  have open_ {u u' : Site} (hu : u ∈ box (L*2^n)) (ux : t*(2:ℝ)^n ≤ dist u x) (ud : t*(2:ℝ)^n ≤ dist u d)
      (ub : t*(2:ℝ)^n ≤ dist u b) (e₁ : crossed ν u u' x d = g) (e₂ : crossed ν u u' x b ≤ g) :
      loaded ν u u' x d b*(c*X) ≤ 2*(K*(X*B)*g) := by
    have h₁ := loaded_exchange hν u u' x d b
    rw [e₁] at h₁
    have h₂ := mul_le_mul (h.vertex _ hx _ hd _ hu (ux.trans_eq (dist_comm _ _)) (ud.trans_eq (dist_comm _ _)))
      e₂ (crossed_nonneg hν _ _ _ _) (by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (h.vertex _ hx _ hb _ hu (ux.trans_eq (dist_comm _ _))
      (ub.trans_eq (dist_comm _ _))) hg.le
    have h₄ := mul_le_mul_of_nonneg_left (h.low _ hu _ hx) (corr_nonneg hν _ : 0 ≤ loaded ν u u' x d b)
    exact (h₄.trans (h₁.trans (add_le_add h₂ h₃))).trans_eq (two_mul _).symm
  have n₁ := near hy x₁ d₁ rfl rfl
  have n₂ := near hy' x₂ d₂ (crossed_comm _ _ _ _) (vertex_comm _ _ _)
  have o₁ := open_ hy x₁ d₁ b₁ rfl hle
  have o₂ := open_ hy' x₂ d₂ b₂ (crossed_comm _ _ _ _) ((crossed_comm _ _ _ _).trans_le hle)
  have hl (u u' p q r : Site) : 0 ≤ loaded ν u u' p q r := corr_nonneg hν _
  have hT := triple_exchange hν y y' x b d
  have p₁ := mul_le_mul n₁ o₂ (mul_nonneg (hl _ _ _ _ _) (by positivity)) (by positivity)
  have p₂ := mul_le_mul o₁ n₂ (mul_nonneg (hl _ _ _ _ _) (by positivity)) (by positivity)
  have hfin : triple ν y y' x b d*(c*X)^2*g ≤ 4*K^2*(X*B)*(B^2*g+X*B*w)*g := by
    have h₁ := mul_le_mul_of_nonneg_right hT (sq_nonneg (c*X))
    linarith only [h₁,p₁,p₂]
  have hcan := le_of_mul_le_mul_right hfin hg
  have hin : B^2*g+X*B*w ≤ (2*K^2+K)*(B^2*X^2) := by
    have h₁ := mul_le_mul_of_nonneg_left hg' (sq_nonneg B)
    have h₂ := mul_le_mul_of_nonneg_left hw' (mul_pos hX hB).le
    linarith only [h₁,h₂]
  have hall := hcan.trans (mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 4*K^2*(X*B)))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hX 2)
  change triple ν y y' x b d*c^2*X^2 ≤ 4*K^3*(2*K+1)*(B^3*X)*X^2
  linarith only [hall]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
