module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Trial

/-! It suffices to test one-root bounds on high records of the
susceptibility divided by the radius. Below a fixed threshold we can
use just the unit scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing

open Critical Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Weak (quotient Peak scaleCost)

variable {β A C D R : ℝ} {N L i j : ℕ} {hb : β ∈ Set.Ioc 0 betaChi}

theorem quotient_pos (hb : β ∈ Set.Ioc 0 betaChi) (i : ℕ) : 0 < quotient β (2^i) :=
  div_pos (positive hb _) (by positivity)

theorem Cost.compare (h : Cost hb A N L i) (hA : 0 ≤ A) (hL : 4 ≤ L) (hij : i+2 ≤ j)
    (hQ : quotient β (2^j) ≤ C * quotient β (2^i)) : Cost hb (1372*A*C) N L j := by
  have hi := positive hb (2^i)
  have he : (2:ℝ)^i / 2^j * (X β (2^j) / X β (2^i)) =
      quotient β (2^j) / quotient β (2^i) := by
    unfold quotient
    push_cast
    field_simp
  refine (h.step hA hL hij).mono ?_
  rw [mul_assoc,he]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (quotient_pos hb i)).mpr hQ) (by positivity)

theorem high (hL : 4 ≤ L)
    (h : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ i : ℕ, (2:ℝ)^i * m β ≤ D →
      Peak β i → R ≤ quotient β (2^i) → ∀ᶠ N in atTop, Cost (in_band hb) A N L i) :
    ∃ B > (0:ℝ), ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ j : ℕ,
      (2:ℝ)^j * m β ≤ D → ∀ᶠ N in atTop, Cost (in_band hb) B N L j := by
  have hc := NonGaussian.Threshold.betaChi_pos
  have hx : betaChi/2 ∈ Set.Ioc 0 betaChi := ⟨half_pos hc,half_le_self hc.le⟩
  obtain ⟨A₀,h₀,hu⟩ := fixed 0
  obtain ⟨A₁,_,hv⟩ := fixed 1
  let U := max A₀ (max A₁ A)
  have hu₀ : A₀ ≤ U := le_max_left ..
  have hu₁ : A₁ ≤ U := le_trans (le_max_left ..) (le_max_right ..)
  have hu₂ : A ≤ U := le_trans (le_max_right ..) (le_max_right ..)
  have hu' := h₀.trans_le hu₀
  let C := max (scaleCost 4) (scaleCost 4 * R / quotient (betaChi/2) (2^0))
  have hs : 0 < scaleCost 4 := Weak.scaleCost_pos (by decide)
  have hc₁ : scaleCost 4 ≤ C := le_max_left ..
  have hC := hs.trans_le hc₁
  refine ⟨max U (1372*U*C),hu'.trans_le (le_max_left ..),fun β hb j hw => ?_⟩
  have hbase (N : ℕ) := (hu β hb N L (by omega)).mono hu₀
  rcases lt_or_ge j 2 with hj|hj
  · interval_cases j
    · exact Eventually.of_forall fun N => (hbase N).mono (le_max_left ..)
    · exact Eventually.of_forall fun N =>
        (hv β hb N L (by omega)).mono (hu₁.trans (le_max_left ..))
  have hβ := in_band hb
  have hpow : 4 ≤ (2:ℕ)^j := (Nat.pow_le_pow_right (by decide : 0<2) hj)
  obtain ⟨i,hp,hi,hq⟩ := Weak.pick hβ (by decide : 1 ≤ 4) hpow
  have hij : i+2 ≤ j := by
    refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_
    rwa [pow_add,mul_comm]
  rcases le_or_gt R (quotient β (2^i)) with he|he
  · refine (h β hb i (dyadic_mono hβ (by omega) hw) hp he).mono fun N hn => ?_
    exact ((hn.mono hu₂).compare hu'.le hL hij (hq.trans
      (mul_le_mul_of_nonneg_right hc₁ (quotient_pos hβ i).le))).mono (le_max_right ..)
  · have hq₀ : quotient (betaChi/2) (2^0) ≤ quotient β (2^0) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
        Threshold.free_twoPoint_mono hx.1.le hb.1 x) (Nat.cast_nonneg _)
    have hq' : quotient β (2^j) ≤ C * quotient β (2^0) :=
      hq.trans ((mul_le_mul_of_nonneg_left he.le hs.le).trans
        (((div_le_iff₀ (quotient_pos hx 0)).mp (le_max_right ..)).trans
          (mul_le_mul_of_nonneg_left hq₀ hC.le)))
    exact Eventually.of_forall fun N =>
      ((hbase N).compare hu'.le hL hj hq').mono (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing
