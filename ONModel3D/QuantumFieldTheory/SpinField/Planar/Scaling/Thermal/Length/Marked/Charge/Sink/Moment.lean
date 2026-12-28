module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Residence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Sink.Six
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing the finite-sink exchange on two subwindows and
comparing the positive second moment with the third. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Sink

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)
open Return (Active)

open Collision (State)
open ResidencePower
open Bridge (background)
open Qualification (amplitude)

variable {ν : State} {C ρ κ : ℝ} {D r R : ℕ} {E F : Finset Site} {b : Site}

/-- Use the moment of odd order chosen after fixing the charge slope.
The last comparison replaces the unshifted sink by its translates. -/
theorem moment (hρ : 0 ≤ ρ) (hr : ρ < 3) (hC : 0 < C) (D : ℕ) :
    ∃ M > (0:ℝ), ∀ (β : Band) (i j : ℕ) (b : Site),
      let ν := XY.freeState (β:ℝ)
      let r : ℕ := 2^i
      let R : ℕ := 2^j
      2 * extent D * r ≤ R → b ∈ Encounter.cube (fun _ => 10*(R:ℤ)) R →
      Bounds ν r R C → Charge.Regular (amplitude ν) (-ρ) ((2:ℝ)^ρ) r →
      ∀ E F : Finset Site, E ⊆ near r → F ⊆ far D r →
        (∑ x ∈ E, ∑ y ∈ F, max 0 (second ν b x y))^2 ≤
          M * ((r:ℝ)^3 * amplitude ν r)^3 * ∑ x ∈ shell D r, background ν (x-b) 0 x := by
  obtain ⟨m, hm, h₃, _, hdeg⟩ := NearLeg.exists_order hr 0
  obtain ⟨K, hK, hk⟩ := Payment.separated hρ hr D m
  obtain ⟨M, hM, hh⟩ := Residence.second hρ hr (mul_pos hK hC) D m hm h₃ hdeg
  refine ⟨M*C, mul_pos hM hC, ?_⟩
  intro β i j b ν r R hg hb h hi E F hE hF
  have hν := Active.band β
  have hw : 0 < amplitude ν r := hν.amplitude_pos r
  refine (hh β i b ?_ hi E F hE hF).trans ?_
  · intro l hl hu X Y hn hy hs hf
    have ht := hk β i j b hg hb hi l hl hu X Y hn hy hs hf
    have hp := h.pay b (remote hb).1
    refine ht.trans ?_
    have hq := mul_le_mul_of_nonneg_left hp (show 0 ≤ K *
      ((↑(extent D * r : ℕ) : ℝ)^ρ * amplitude ν r)^m * ((l:ℝ)^(-ρ))^m by positivity)
    exact hq.trans_eq (by ring)
  · have hu := Finset.sum_le_sum (s := shell D r)
      (fun x hx => first_le hν h hg hb hx)
    rw [← Finset.mul_sum] at hu
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
    ring

private theorem sum_exchange (hν : Active ν) (hC : 0 < C) (hκ : 0 < κ)
    (h : Bounds ν r R C) (hg : 2 * extent D * r ≤ R)
    (hb : b ∈ Encounter.cube (fun _ => 10*(R:ℤ)) R)
    (hE : E ⊆ near r) (hF : F ⊆ far D r)
    (he : 1/8 * (r:ℝ)^3 ≤ E.card) (hf : 1/8 * (r:ℝ)^3 ≤ F.card)
    (hd : ∀ x ∈ near r, ∀ y ∈ far D r, (8*C+1) * twoPoint ν (y-x) ≤ twoPoint ν x)
    (hk : ∀ x ∈ near r, ∀ y ∈ far D r, κ * amplitude ν r ^ 2 ≤ Charge.kernel ν (y-x)) :
    κ / 64 * ((r:ℝ)^3 * amplitude ν r)^2 ≤
      2 * (∑ x ∈ E, ∑ y ∈ F, max 0 (second ν b x y)) +
      4 * (C * amplitude ν r) * ∑ x ∈ E, ∑ y ∈ F, background ν (y-b) 0 (y-x) := by
  have hu := Finset.sum_le_sum (s := E) fun x hx =>
    Finset.sum_le_sum (s := F) fun y hy =>
      (hk x (hE hx) y (hF hy)).trans
        (exchange hν hC h hg hb (hE hx) (hF hy) (hd x (hE hx) y (hF hy)))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hu
  have hp := mul_le_mul he hf (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ κ * amplitude ν r ^ 2 by positivity)
  linarith only [hh, hu]

private theorem alternative {M n w t u v : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hC : 0 < C) (hn : 0 < n) (hw : 0 < w) (hm : t^2 ≤ M * (n*w)^3 * u)
    (hs : κ/64 * (n*w)^2 ≤ 2*t + 4*(C*w)*v) :
    let δ := min ((κ/256)^2/M) ((κ/256)/(2*C))
    δ * n * w ≤ u ∨ δ * n^2 * w ≤ v := by
  intro δ
  by_cases ht : κ/256 * (n*w)^2 ≤ t
  · left
    have hv := (pow_le_pow_left₀ (by positivity) ht 2).trans hm
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left _ _) hn.le) hw.le).trans ?_
    apply le_of_mul_le_mul_left _ (show 0 < M * (n*w)^3 by positivity)
    refine le_trans ?_ hv
    have hc : (κ/256)^2 / M * M = (κ/256)^2 := div_mul_cancel₀ _ hM.ne'
    exact le_of_eq (by
      calc
        _ = ((κ/256)^2 / M * M) * (n*w)^4 := by ring
        _ = _ := by rw [hc]; ring)
  · right
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (sq_nonneg n)) hw.le).trans ?_
    apply le_of_mul_le_mul_left _ (show 0 < 4 * (C*w) by positivity)
    have hu : 2*(κ/256) * (n*w)^2 ≤ 4*(C*w)*v := by linarith only [hs, ht]
    refine le_trans ?_ hu
    have hc : (κ/256) / (2*C) * (2*C) = κ/256 := div_mul_cancel₀ _ (by positivity)
    exact le_of_eq (by
      calc
        _ = 2 * ((κ/256) / (2*C) * (2*C)) * (n*w)^2 := by ring
        _ = _ := by rw [hc])

/-- The lower estimate holds separately for every sink of the outer cube.
The larger of the two terms may depend on that sink. -/
theorem readings (hρ : 0 ≤ ρ) (hr : ρ < 3) (hC : 0 < C) :
    ∃ D : ℕ, ∃ δ > (0:ℝ), ∀ (β : Band) (i j : ℕ),
      let ν := XY.freeState (β:ℝ)
      let r : ℕ := 2^i
      let R : ℕ := 2^j
      2 * extent D * r ≤ R → Bounds ν r R C →
      Charge.Regular (amplitude ν) (-ρ) ((2:ℝ)^ρ) r →
      ∀ E F : Finset Site, E ⊆ near r → F ⊆ far D r →
      1/8 * (r:ℝ)^3 ≤ E.card → 1/8 * (r:ℝ)^3 ≤ F.card →
      ∀ b ∈ Encounter.cube (fun _ => 10*(R:ℤ)) R,
        δ * (r:ℝ)^3 * amplitude ν r ≤ (∑ x ∈ shell D r, background ν (x-b) 0 x) ∨
        δ * (r:ℝ)^6 * amplitude ν r ≤ ∑ x ∈ E, ∑ y ∈ F, background ν (y-b) 0 (y-x) := by
  obtain ⟨D, hd⟩ := drop (show 0 < 8*C+1 by positivity)
  obtain ⟨κ, hκ, hk⟩ := kernel hρ D
  obtain ⟨M, hM, hm⟩ := moment hρ hr hC D
  refine ⟨D, min ((κ/256)^2/M) ((κ/256)/(2*C)), by positivity, ?_⟩
  intro β i j ν r R hg h hi E F hE hF he hf b hb
  have hν := Active.band β
  have hr' : 0 < r := by unfold r; positivity
  have hs := sum_exchange hν hC hκ h hg hb hE hF he hf
    (hd hν r hr') (hk β i hi)
  rw [show (r:ℝ)^6 = ((r:ℝ)^3)^2 by ring]
  exact alternative hM hκ hC (by positivity : 0 < (r:ℝ)^3)
    (hν.amplitude_pos r) (hm β i j b hg hb h hi E F hE hF) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Sink
end
