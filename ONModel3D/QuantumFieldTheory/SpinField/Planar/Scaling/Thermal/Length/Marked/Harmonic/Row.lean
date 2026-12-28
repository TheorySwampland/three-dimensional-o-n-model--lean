module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic.Patch

/-! A positive fraction of first endpoints have a large sum over
the second endpoint. This is a statement about the free state at
the actual temperature, before any limit in the observation scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic

open Filter MeasureTheory NonGaussian Bridge
open Collision (State)
open Collision.Fusion (A B)
open Collision.Fusion.Estimate (H Apart excess)
open StatisticalMechanics.PhaseDiagram
open Return (Active)

variable {ν : State} {δ a t p ρ C : ℝ} {r : ℕ} {u : Site} {Y V : Finset Site}

variable {c K D d : ℝ}

theorem force (p : Degree ρ) (hδ : 0 < δ) (hc : 0 < c) (hK : 0 < K) (hD : 0 < D) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ ∀ (β : Band) (r : ℕ) (x u v : Site) (Y : Finset Site) (g b : ℝ),
      let ν := XY.freeState (β:ℝ)
      0 < r → 0 < g → 0 < b → Y ⊆ box r → δ * (r:ℝ)^3 ≤ Y.card →
      d ≤ (r:ℝ)^p.q * b → (∀ y ∈ Y, (r:ℝ) ≤ dist x y) →
      Charges p ν x u v Y r (D * (g*b) * ((r:ℝ)^p.q * b)^p.n) →
      (∀ y ∈ Y, c * (g*b^2) ≤ excess ν x u v y + K*b*H ν x y u) →
      a * (g*b) ≤ H ν x u v ∨ a * (r:ℝ)^3 * (g*b) ≤ ∑ y ∈ Y, H ν x u y := by
  obtain ⟨F,hF,hf⟩ := first_bound p hD hd (show 0 < δ*c/4 by positivity)
  let a := min (δ*c/(4*K)) (δ*c/(4*F))
  refine ⟨a,by unfold a; positivity,?_⟩
  intro β r x u v Y g b ν hr hg hb hsub hvol hd' hq hs hp
  by_contra! h
  have hβ := in_band β.property
  obtain ⟨Ω,inst,μ,fin,w,hμ,he,hm⟩ := expose p hβ.1.le x u v (by positivity) hs hq
    (c * (g*b^2)/4) (by positivity)
  have hl (y) (hy : y ∈ Y) :
      (3*c/4) * (g*b^2) ≤ (∫ s, w y s ∂μ) + K*b*H ν x u y := by
    rw [show H ν x u y = H ν x y u from fourPoint_comm_right ν x x u y]
    linarith only [hp y hy,he y hy]
  have h₁ := Finset.card_nsmul_le_sum Y _ _ hl
  rw [nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right hvol (show 0 ≤ 3*c/4 * (g*b^2) by positivity)).trans
    (h₁.trans (add_le_add (hf hr hsub (mul_pos hg hb) hb hd' hμ hm) le_rfl))
  have h₃ : H ν x u v < δ*c/(4*F) * (g*b) :=
    h.1.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have h₄ : (∑ y ∈ Y, H ν x u y) < δ*c/(4*K) * (r:ℝ)^3 * (g*b) :=
    h.2.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (by positivity)) (by positivity))
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at h₃
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at h₄
  linarith only [h₂,mul_lt_mul_of_pos_left h₃ (show 0 < (r:ℝ)^3 * b by positivity),
    mul_lt_mul_of_pos_left h₄ hb]

private theorem row (hν : Active ν) (ha : 0 < a) (ht : 0 ≤ t)
    (hv : δ * (r:ℝ)^3 ≤ V.card)
    (hap : ∀ v ∈ V, Apart r δ u v Y)
    (hs : ∀ v ∈ V, a * t ≤ H ν (anchor r) u v ∨
      a * (r:ℝ)^3 * t ≤ ∑ y ∈ Y, H ν (anchor r) u y) :
    min (δ*a) a * (r:ℝ)^3 * t ≤ ∑ v ∈ box (5*r/2), H ν (anchor r) u v := by
  have hm (S : Finset Site) (hS : S ⊆ box (5*r/2)) :
      (∑ v ∈ S, H ν (anchor r) u v) ≤ ∑ v ∈ box (5*r/2), H ν (anchor r) u v :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => hν.H_nonneg ..)
  by_cases h : ∀ v ∈ V, a*t ≤ H ν (anchor r) u v
  · have h₁ := Finset.card_nsmul_le_sum V _ _ h
    rw [nsmul_eq_mul] at h₁
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left (δ*a) a) (by positivity)) ht) ?_
    rw [show δ * a * (r:ℝ)^3 * t = δ * (r:ℝ)^3 * (a*t) by ring]
    exact (mul_le_mul_of_nonneg_right hv (by positivity)).trans
      (h₁.trans (hm V fun v hv' => (hap v hv').right))
  · push Not at h
    obtain ⟨v,hv',hn⟩ := h
    have h₁ := (hs v hv').resolve_left hn.not_ge
    have h₂ : Y ⊆ box (5*r/2) := (hap v hv').near.trans (Critical.Cut.box_subset (by omega))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_right (δ*a) a) (by positivity)) ht).trans (h₁.trans (hm Y h₂))

theorem rows (hp : 0 < p) (hC : 1 ≤ C) (hρ : 3/2 < ρ) (hρ' : ρ < 3) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∀ᶠ j : ℕ in atTop, ∀ β : Band,
      let ν := XY.freeState (β:ℝ)
      let r := (2:ℕ)^j
      Charge.Regular (boxSum ν) p C r → Charge.Regular (B ν) (-ρ) C r →
      ∃ U : Finset Site, U ⊆ box (5*r/2) ∧ δ * (r:ℝ)^3 ≤ U.card ∧
        ∀ u ∈ U, a * (r:ℝ)^3 * (A ν r * B ν r) ≤
          ∑ v ∈ box (5*r/2), H ν (anchor r) u v := by
  have hρ₀ : 0 ≤ ρ := by linarith only [hρ]
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨m⟩ := degree hρ'
  obtain ⟨δ,b,K,hδ,hb,hK,hp'⟩ := patch hp hρ₀ hρ' hC
  obtain ⟨j₀,P,hP,ht⟩ := charges m hρ₀ hρ' hC' hδ
  obtain ⟨e,he,hl⟩ := m.floor hρ₀ hC'
  obtain ⟨a,ha,hf⟩ := force m hδ hb hK hP he
  refine ⟨δ,min (δ*a) a,hδ,by positivity,?_⟩
  filter_upwards [hp',eventually_ge_atTop j₀] with j hj hj' β
  intro ν r hx hr
  have hν := Active.band β
  have hR : 0 < r := by unfold r; positivity
  obtain ⟨U,V,Y,hU,hV,hY,hbox⟩ := hj β hx hr
  have hV' : 0 < (V.card:ℝ) := lt_of_lt_of_le (by positivity) hV
  obtain ⟨v₀,hv₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hV')
  refine ⟨U,fun u hu => (hbox u hu v₀ hv₀).1.left,hU,fun u hu => ?_⟩
  have h₀ := hν.A_pos hR
  have h₁ := hν.amplitude_pos r
  refine row hν ha (mul_pos h₀ h₁).le hV (fun v hv => (hbox u hu v hv).1) ?_
  intro v hv
  obtain ⟨hy,hbg⟩ := hbox u hu v hv
  have hxu := (outside hy.left).1
  have hxv := (outside hy.right).1
  have hxy (y : Site) (hy' : y ∈ Y) : (r:ℝ) ≤ dist (anchor r) y :=
    (outside (Critical.Cut.box_subset (show r ≤ 5*r/2 by omega) (hy.near hy'))).1
  exact hf β r (anchor r) u v Y _ _ hR h₀ h₁ hy.near hY (hl β j hr) hxy
    (ht β j hj' hr _ u v Y hy hxu hxv) hbg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic
