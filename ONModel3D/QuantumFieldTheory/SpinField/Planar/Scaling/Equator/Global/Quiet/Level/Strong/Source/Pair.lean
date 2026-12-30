module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Inversion.Conjugate
public import UniqueCFT.Entropy.Contact.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Small disks have paired preparations, one with the original
global cost and a close restriction with the local cost. The estimate
transports by any common symmetry of the source and the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Read
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N P Q X : VonNeumannAlgebra H} {x y Ω : H} {C D B ε δ m r d : ℝ}

def Paired (M : VonNeumannAlgebra H) (Ω x : H) (C D ε : ℝ) : Prop :=
  Prepares M Ω x C ∧ ∃ y, ‖y‖ = 1 ∧ Prepares M Ω y D ∧ Align.Close M x y ε

theorem Paired.transport (u : Motion H) (hΩ : u Ω = Ω) (hx : u x = x)
    (hM : conjugate u M = N) (h : Paired N Ω x C D ε) : Paired M Ω x C D ε := by
  obtain ⟨hp,y,hy,hp',hc⟩ := h
  refine ⟨hp.transport u hΩ hM hx,u.symm y,(u.symm.norm_map y).trans hy,
    hp'.transport u hΩ hM (u.apply_symm_apply y),?_⟩
  intro a ha hn
  have hN := conjugate_mem u ha
  rw [hM] at hN
  have hb : ‖u.conjStarAlgEquiv a‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.norm_map]
    exact (a.le_of_opNorm_le hn _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have he (w : H) : expect w a = expect (u w) (u.conjStarAlgEquiv a) := by
    rw [expect_apply,expect_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.inner_map_map]
  rw [he x,he (u.symm y),hx,u.apply_symm_apply]
  exact hc _ hN hb

theorem Paired.charge (h : Paired M Ω x (C * (m^d)^4) (C * ((m*r)^d)^4) ε)
    (hm : 1 ≤ m) (hr : r ≤ 1) (hg : 1 ≤ m*r) (hd : d ∈ Set.Icc (0:ℝ) 3) (hc : 0 ≤ C)
    (he : ε ≤ ((m^36)⁻¹)^16/8) (hx : ‖x‖ = 1)
    (hb : SlitBound M Ω P Q X B) (hp : P ≤ M) (hq : Q ≤ M ∨ M.commutant ≤ Q) (ha : X ≤ M) :
    chargeAt x P Q X ≤ ENNReal.ofReal (Opening.price C * B * (m*r)^36) := by
  obtain ⟨h₁,y,hy,h₂,h₃⟩ := h
  exact Opening.local_charge hb hp hq ha hc hd hm hr hg h₁ h₂ hx hy
    (fun _ ha hn => (h₃ _ ha hn).trans he)

def Caps (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, τ < 1 → ∀ k : ℕ, ∀ᶠ T : ℝ in atTop,
    let m := T^(1/(3-Δ))
    ∀ r : ℝ, m^(-τ) ≤ r → r ≤ 1 →
      Paired (planeNet G.net (Metric.ball 0 r)) G.vacuum (ξ T)
        (C*T^4) (C*(T*r^(3-Δ))^4) (1/(m*r)^k)

def Controls (M : VonNeumannAlgebra H) (Ω x : H) (A : ℝ) : Prop :=
  ∀ {P Q X B}, SlitBound M Ω P Q X B → P ≤ M → (Q ≤ M ∨ M.commutant ≤ Q) → X ≤ M →
    chargeAt x P Q X ≤ ENNReal.ofReal (A*B)

theorem Caps.controls {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ : ℝ}
    (h : Caps G ξ F Δ) (hΔ : Δ ∈ Set.Ioo (0:ℝ) 1) (hn : ∀ T, ‖ξ T‖ = 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ τ : ℝ, τ < 1 → ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      ∀ r : ℝ, m^(-τ) ≤ r → r ≤ 1 →
      ∀ (M : VonNeumannAlgebra H) (u : Motion H), u G.vacuum = G.vacuum → u (ξ T) = ξ T →
        conjugate u M = planeNet G.net (Metric.ball 0 r) →
        Controls M G.vacuum (ξ T) (L*(m*r)^36) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨Opening.price C,Opening.price_pos hC.le,fun τ hτ => ?_⟩
  obtain ⟨k,hk⟩ := Opening.comparison_power hτ
  have hd : 0 < 3-Δ := by linarith only [hΔ.2]
  have ht := tendsto_rpow_atTop (one_div_pos.mpr hd)
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop 8,h τ hτ k] with T hT hm h'
  intro m r hr hr' M u hΩ hx hM P Q X B hB hP hQ hX
  obtain ⟨h₁,h₂⟩ := hk m hm r hr
  have hm' : 1 ≤ m := (by norm_num : (1:ℝ) ≤ 8).trans hm
  have hp := (h' r hr hr').transport u hΩ hx hM
  have hv : m^(3-Δ) = T := by
    unfold m
    rw [← Real.rpow_mul hT.le,one_div,inv_mul_cancel₀ hd.ne',Real.rpow_one]
  have hs : Paired M G.vacuum (ξ T) (C * (m^(3-Δ))^4)
      (C * ((m*r)^(3-Δ))^4) (1/(m*r)^k) := by
    have hr₀ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hm') (-τ)).trans_le hr
    rw [Real.mul_rpow (zero_le_one.trans hm') hr₀.le,hv]
    exact hp
  rw [mul_right_comm]
  exact hs.charge hm' hr' h₁ ⟨hd.le,sub_le_self _ hΔ.1.le⟩ hC.le h₂ (hn T) hB hP hQ hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
