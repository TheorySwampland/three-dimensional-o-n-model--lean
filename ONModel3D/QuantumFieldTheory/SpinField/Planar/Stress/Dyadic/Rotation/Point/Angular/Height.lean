module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Bound

/-! # Returning from the good angular tables to every admissible height -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

open QFTInfra.Foundation
open Real (exp)
open Grid (Law)
open Shear (Gap Good Regular gamma rotate slide)
open Harmonic (row seamCost period BoundedCharts Family coeff)

namespace Angular

variable {V : Signal} {L : ℕ → ℝ → ℝ} {ν : Law}
    {N C R b η H : ℝ} {d : ℕ} {t j : Fin 3}

private theorem five (hN : 2000 ≤ N) : 5 ≤ exp (2*N^2) := by
  have h : 1 ≤ N := by linarith only [hN]
  linarith only [hN, le_self_pow₀ h (by decide : 2 ≠ 0), Real.add_one_le_exp (2*N^2)]

private theorem absorb (hN : 2000 ≤ N) {A z : ℝ} (he : z ≤ 5 * exp A) : z ≤ exp (A + 2*N^2) := by
  rw [Real.exp_add, mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_right (five hN) (Real.exp_pos _).le)

private theorem change_weight (hN : 2000 ≤ N) (hd : (d : ℝ) ≤ N)
    (V : Signal) (l : Fin (2*d) → Fin 2) (x : Config 2 (2*d)) :
    ‖weighted V d t j l x b η‖ ≤ exp (32*N^2) * ‖weighted V d t j l x b (η/2)‖ := by
  have hh : weighted V d t j l x b η =
      ((2 : ℂ)^(32*d)) * weighted V d t j l x b (η/2) := by
    simp only [weighted, weight, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [hh, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    (show 2 ≤ exp 1 by linarith only [Real.add_one_le_exp 1]) _).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  push_cast
  linarith only [hd, le_self_pow₀ (show 1 ≤ N by linarith only [hN]) (by decide : 2 ≠ 0)]

theorem Atlas.good (ha : Atlas ν V R N C) (hN : 2000 ≤ N)
    (hc : 0 ≤ C) (hh : 16 * (C+126) ≤ N) (hd : 1 ≤ d) (hd' : (d : ℝ) ≤ N)
    (hb : |b| ≤ N^16) (hl : 0 ≤ H)
    (hm : ∀ a ∈ spectrum V N C d, Harmonic.CoeffBound N |b| H a)
    (l : Fin (2*d) → Fin 2) {x : Config 2 (2*d)}
    (hx : Test N t j x η) (hη : 2 * cutoff R ≤ η) {u : ℝ} (hu : |u| ≤ 1/4)
    (hg : Good t j (gamma N) (slide t j u ∘ x)) :
    ‖weighted V d t j l (slide t j u ∘ x) b η‖ ≤ exp (H + 38*N^2) := by
  obtain ⟨F, hf, _, he⟩ := ha d hd hd' t j hx.axis l _ (η/2) (by linarith only [hη])
    ((half_le_self hx.pos.le).trans hx.unit) (hx.gap.slide hx.axis hu) hg
  have hmode := hm (coeff (row F 0)) ⟨hd, F, hf, rfl⟩
  have hu' := he (hx.regular.slide hx.axis hu (by unfold gamma; positivity)) b hb
  have h₁ := (norm_le_norm_sub_add _ _).trans (add_le_add hu'
    (hf.charts.value hN hc hh hb hl hmode 0))
  have hp := Real.one_le_exp_iff.mpr (show 0 ≤ H + 4*N^2 by positivity)
  have h₂ := absorb hN (A := H + 4*N^2) (h₁.trans (by linarith only [Harmonic.eps_le_one hN, hp]))
  refine (change_weight hN hd' V l _).trans
    ((mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

theorem Atlas.cost (ha : Atlas ν V R N C) {D : ℝ} (hs : Slides V R N D)
    (hN : 2000 ≤ N) (hc : 0 ≤ C) (hh : 16 * (C+126) ≤ N)
    (hrem : 10 * exp (D * N^17) * (1 / 2 : ℝ)^Shear.degree N ≤ exp (-(3 * N^8)))
    (hd : 1 ≤ d) (hd' : (d : ℝ) ≤ N) (hb : b ∈ Icc 0 (N^16)) (hl : 0 ≤ H)
    (hm : ∀ a ∈ spectrum V N C d, Harmonic.CoeffBound N b H a) :
    Cost V N d b (H + 40*N^2) := by
  intro t j l x s η he hx
  have hu := he.trans_le hb.2
  rcases lt_or_ge η (2 * cutoff R) with hη | hη
  · exact (hs.thin d hd hd' t j l x s η hu hx hη).trans
      (Real.one_le_exp_iff.mpr (by positivity))
  obtain ⟨f, hf, hm', hf'⟩ := hs.disk d hd hd' t j l x s η hu hx hη
  have hn : ((2*d : ℕ) : ℝ) ≤ 2*N := by push_cast; linarith only [hd']
  have hr : (N^4)⁻¹ ≤ 1/16 := by
    have hv : 1 ≤ N := by linarith only [hN]
    rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num : (0 : ℝ) < 16)]
    linarith only [hN, le_self_pow₀ hv (by decide : 4 ≠ 0)]
  have hv := Shear.good_disk (x := x) hx.axis hN hn hr (by norm_num) hrem hf hm'
    (B := exp (H + 38*N^2)) (by
      intro y hy hg
      rw [hf' y hy]
      exact ha.good hN hc hh hd hd' hu hl (by rwa [he]) l hx hη
        (Shear.shear_size hN hr (by norm_num) hy) hg)
  have h₀ := hf' 0 (left_mem_Icc.mpr zero_le_one)
  have hslide : slide t j (1/16*0) ∘ x = x := by ext i; simp
  rw [Complex.ofReal_zero, hslide] at h₀
  rw [← h₀, show H + 40*N^2 = H + 38*N^2 + 2*N^2 by ring]
  refine absorb hN ?_
  have hp : exp (-(3*N^8)) ≤ exp (H + 38*N^2) :=
    Real.exp_le_exp.mpr ((neg_nonpos.mpr (by positivity)).trans (by positivity))
  linarith only [hv, hp]

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
