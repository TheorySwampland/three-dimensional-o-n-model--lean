module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Small

/-! At a small relative charge ratio the one-segment estimate reduces
the split pair to its two repeated endpoints. Otherwise the direct
bound suffices. Exchanging the two signs repeats the argument for the
second pair, with both widths chosen independently. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling Scaling.Collision
open Threshold (twoPoint_nonneg)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem estimate {ε C A B p q X Y Z L : ℝ} (he : 0 < ε) (hc : 0 < C)
    (hx : 0 ≤ X) (hl : 0 ≤ L) (hs : q ≤ ε * p → p * X ≤ C * (Y + Z))
    (hy : Y ≤ A * L) (hz : Z ≤ A * L) (hw : q * X ≤ B * L) :
    p * X ≤ max (2 * C * A) (B / ε) * L := by
  by_cases h : q ≤ ε * p
  · refine (hs h).trans ((mul_le_mul_of_nonneg_left (add_le_add hy hz) hc.le).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) hl)
    exact le_of_eq (by ring)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hl)
    have hp := (le_div_iff₀' he).mpr (le_of_not_ge h)
    refine (mul_le_mul_of_nonneg_right hp hx).trans ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hw he.le

private theorem wick (h : Magnetic ν S z μ Δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ j : ℕ, ∀ x y u v : Site,
      Band j x u → Band j x v → Band j y u → Band j y v →
      rate ν j * U ν x y u v ≤ D * (mass ν j * amp ν j) := by
  obtain ⟨_,P,_,hP,hm⟩ := pair h
  refine ⟨2 * P^2, by positivity, ?_⟩
  intro j x y u v hxu hxv hyu hyv
  have hn : 0 ≤ Bridge.deficit ν x y u v := by
    rw [StatisticalMechanics.free_unique h.free Threshold.free_at_chi]
    exact Bridge.deficit_nonneg Threshold.betaChi_pos.le ..
  have hu : U ν x y u v ≤ twoPoint ν (u-x) * twoPoint ν (v-y) +
      twoPoint ν (v-x) * twoPoint ν (u-y) := sub_nonneg.mp hn
  have hp := (hm j).2.2.2
  have hm' := mul_pos hP (mass_pos h.free j)
  have h₁ := mul_le_mul (hp _ hxu.symm.1) (hp _ hyv.symm.1) (twoPoint_nonneg h.free _) hm'.le
  have h₂ := mul_le_mul (hp _ hxv.symm.1) (hp _ hyu.symm.1) (twoPoint_nonneg h.free _) hm'.le
  refine (mul_le_mul_of_nonneg_left (hu.trans (add_le_add h₁ h₂)) (rate_pos h.free j).le).trans_eq ?_
  rw [← rate_mul h.free j]
  ring

theorem upper (h : Magnetic ν S z μ Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, i+5 ≤ j → ∀ x y u v : Site,
      Band j x u → Band j x v → Band j y u → Band j y v → ‖u-v‖ ≤ (2:ℝ)^i →
      rate ν i * U ν x y u v ≤ C * mass ν j * amp ν j ∧
      (x = y → rate ν i * U ν x y u v ≤ C * (amp ν j)^2) ∧
      ∀ k : ℕ, k+5 ≤ j → ‖x-y‖ ≤ (2:ℝ)^k →
        rate ν i * rate ν k * U ν x y u v ≤ C * (amp ν j)^2 := by
  obtain ⟨ε,C,hε,hC,hs⟩ := small h
  obtain ⟨B,hB,hsimple⟩ := simple h
  obtain ⟨_,_,hkernel⟩ := kernel h
  obtain ⟨D,_,hwick⟩ := wick h
  let M := max (2 * C * B) (D / ε)
  let T := max (2 * C * 1) (B / ε)
  have hM : 0 < M := (show 0 < 2 * C * B by positivity).trans_le (le_max_left ..)
  have single (i j : ℕ) (hij : i+5 ≤ j) (x y u v : Site)
      (hxu : Band j x u) (hxv : Band j x v) (hyu : Band j y u) (hyv : Band j y v)
      (huv : ‖u-v‖ ≤ (2:ℝ)^i) :
      rate ν i * U ν x y u v ≤ M * (mass ν j * amp ν j) :=
    estimate hε hC (nonneg h.free ..) (mul_pos (mass_pos h.free j) (amp_pos h.free j)).le
      (fun hr => hs i j hij hr x y u v hxu hxv huv)
      ((hsimple j x y u hxu hyu).trans_eq (mul_assoc ..))
      ((hsimple j x y v hxv hyv).trans_eq (mul_assoc ..))
      (hwick j x y u v hxu hxv hyu hyv)
  have repeated (i j : ℕ) (hij : i+5 ≤ j) (x u v : Site)
      (hxu : Band j x u) (hxv : Band j x v) (huv : ‖u-v‖ ≤ (2:ℝ)^i) :
      rate ν i * U ν x x u v ≤ T * (amp ν j)^2 := by
    have hw : U ν x x u v ≤ B * mass ν j * amp ν j :=
      (Bridge.fourPoint_swap ..).trans_le (hsimple j u v x hxu.symm hxv.symm)
    refine estimate (A := 1) (B := B) hε hC (nonneg h.free ..) (sq_nonneg _)
      (fun hr => hs i j hij hr x x u v hxu hxv huv)
      ((hkernel j x u hxu).2.trans_eq (one_mul _).symm)
      ((hkernel j x v hxv).2.trans_eq (one_mul _).symm) ?_
    refine (mul_le_mul_of_nonneg_left hw (rate_pos h.free j).le).trans_eq ?_
    rw [← rate_mul h.free j]
    ring
  let K := max (2 * C * T) (M / ε)
  let L := max M (max T K)
  have hm : M ≤ L := le_max_left ..
  have ht : T ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hk : K ≤ L := (le_max_right ..).trans (le_max_right ..)
  refine ⟨L,hM.trans_le hm,?_⟩
  intro i j hij x y u v hxu hxv hyu hyv huv
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc]
    exact (single i j hij x y u v hxu hxv hyu hyv huv).trans (mul_le_mul_of_nonneg_right hm
      (mul_pos (mass_pos h.free j) (amp_pos h.free j)).le)
  · rintro rfl
    exact (repeated i j hij x u v hxu hxv huv).trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  · intro k hkj hxy
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
    have hp := (rate_pos h.free k).le
    have hswap (a b : Site) : U ν x y a b = U ν a b x y := Bridge.fourPoint_swap ..
    refine estimate (q := rate ν j) (Y := rate ν k * U ν x y u u) (Z := rate ν k * U ν x y v v)
      (A := T) (B := M) hε hC (mul_nonneg hp (nonneg h.free ..)) (sq_nonneg _) ?_ ?_ ?_ ?_
    · intro hr
      rw [mul_left_comm, ← mul_add, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hs i j hij hr x y u v hxu hxv huv) hp
    · rw [hswap]
      exact repeated k j hkj u x y hxu.symm hyu.symm hxy
    · rw [hswap]
      exact repeated k j hkj v x y hxv.symm hyv.symm hxy
    · rw [hswap]
      have hw := single k j hkj u v x y hxu.symm hyu.symm hxv.symm hyv.symm hxy
      refine (mul_le_mul_of_nonneg_left hw (rate_pos h.free j).le).trans_eq ?_
      rw [← rate_mul h.free j]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
