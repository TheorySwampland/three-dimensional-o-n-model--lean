module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Layout

/-! Both scales use the same intact graph. A single loss test
covers all large separations, with the scale ratio entering only
through the size of the near block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open StatisticalMechanics.PhaseDiagram NonGaussian.Bridge
open Scaling.Thermal.Length.Arrival (four)
open Diagonal (Local cost cost_pos)
open Jump (loss tile mem_tile)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I} {B : Finset Site}
    {K m b k g f C T p U : ℝ} {z : Site} {t r M : ℕ}

def constant (K U : ℝ) (M : ℕ) :=
  64 * cost K * (U * (1 + cost K)) * (2*(M:ℝ)^3)

theorem constant_pos (hK : 1 ≤ K) (hU : 0 < U) (hM : 0 < M) :
    0 < constant K U M := by
  have h := cost_pos hK
  unfold constant
  positivity

theorem separated (ht : 12*r ≤ t) {c i u w : Site}
    (hi : i ∈ tile r c) (hu : u ∈ tile r c)
    (hw : w-i ∉ box t) : w-u ∉ box (t/2) := by
  rw [mem_tile,Pressure.box_mem_iff] at hi hu
  intro ha
  apply hw
  rw [Pressure.box_mem_iff] at ha ⊢
  intro j
  have hx := hi j
  have hy := hu j
  have hz := ha j
  simp only [Pi.sub_apply] at hx hy hz ⊢
  omega

theorem two_block (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hr : 1 ≤ r) (ht : 12*r ≤ t) (hd : r ∣ t) (hu : t ≤ M*r)
    (h : Local G q (tile t z) P B K m b)
    (hc : ∀ c, tile r c ⊆ tile t z → ∃ B', Local G q (tile r c) P B' k g f)
    (hU : 0 < U) (hC : 0 ≤ C) (hp₀ : 0 < p) (hT : 0 ≤ T) (y v : I)
    (he : second G q (tile t z) P y v ≤ U * (tile t z).card * b *
      (diagonal G q (tile t z) P y v +
        b / (((tile t z).card:ℝ) * m) * pairs G q (tile t z) P y v))
    (hv : ∀ i ∈ tile t z, p ≤ response G q v (P i))
    (hw : ∀ i ∈ tile t z, ∀ w ∈ tile t z, w-i ∉ box (t/2) →
      response G q (P w) (P i) ≤ C*m)
    (ha : ∀ i ∈ tile t z, ∀ w ∈ tile t z, w-i ∉ box (t/2) →
      four G v (P w) (P i) (P i) q ≤ T)
    (hs : T / p * ratio k g f * (729+C) ≤ m/2) :
    pairs G q (tile t z) P y v ≤ constant K U M * loss G q (tile t z) P y v := by

  obtain ⟨W,hW,hload,hsmall,hfar⟩ := Grid.layout (by omega : 1 ≤ t) hr hd hu z
  have loc (i) (hi : i ∈ tile t z) :
      ∃ B', Local G q (W.near i) P B' k g f := by
    obtain ⟨c,hc'⟩ := hsmall i hi
    rw [hc']
    exact hc c (hc' ▸ W.first i hi)
  obtain ⟨j,hj⟩ := h.nonempty
  obtain ⟨_,hl⟩ := loc j hj
  have hR := ratio_pos hl.one hl.positive hl.double
  have hK := cost_pos h.one
  have hlower (i) (hi : i ∈ tile t z) (u) (hu : u ∈ tile t z) :=
    h.lower i (h.inside hi) u (h.inside hu)
  refine bound (D := tile t z) (a := T/p) (d := ratio k g f*C*(T/p))
    G P W y v hq hQ h.nonempty h.positive.le (by positivity) h.double hK.le
    (by positivity : 0 < U * (1 + cost K)) (by positivity)
    hR.le hW hload hlower (h.bound y v) (h.absorb y v hU.le he) ?_
    (fun i hi => hp₀.trans_le (hv i hi)) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_image] at hS
    obtain ⟨i,hi,rfl⟩ := hS
    obtain ⟨_,hi'⟩ := loc i hi
    exact rows hi' y v

  · intro i hi w hw'
    have hs' : w-i ∉ box (t/2) := fun e =>
      hfar i hi w hw' (Critical.Cut.box_subset (by omega : t/2 ≤ t) e)
    refine (ha i hi w (W.second i hi hw') hs').trans ?_
    exact (div_mul_cancel₀ T hp₀.ne').ge.trans
      (mul_le_mul_of_nonneg_left (hv i hi) (by positivity))
  · intro i hi u hu' w hw'
    have h₁ := W.first i hi hu'
    have h₂ := W.second i hi hw'
    have hwi : w-i ∉ box (t/2) := fun e =>
      hfar i hi w hw' (Critical.Cut.box_subset (by omega : t/2 ≤ t) e)
    have hwu : w-u ∉ box (t/2) := by
      obtain ⟨c,heu⟩ := hsmall i hi
      exact separated ht (heu ▸ hW i hi) (heu ▸ hu') (hfar i hi w hw')
    obtain ⟨_,h'⟩ := loc i hi
    have he := apart h' h.positive hT (hW i hi) hu'
      (fun j hj => hlower w h₂ j (W.first i hi hj))
      (hw i hi w h₂ hwi) (hw u h₁ w h₂ hwu) (ha i hi w h₂ hwi) (ha u h₁ w h₂ hwu)
    rw [mul_assoc (ratio k g f * C)]
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (div_mul_cancel₀ T hp₀.ne').ge.trans
      (mul_le_mul_of_nonneg_left (hv i hi) (by positivity))
  · linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
