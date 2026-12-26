module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Prepare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Short

/-! Cover all mark separations at once. Above the cutoff a short
auxiliary dipole reduces the two-remote-leg word to the one-leg
estimate. Below it two remote partners are reserved outright. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split
open Fusion (Slope)
open Fusion.Estimate (Apart)
open Fusion.Estimate.Triple (layout cutoff in_box)

variable {ν : State} {K δ : ℝ}

private theorem long (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν)
    (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ (R : ℕ) (D : ℝ), 0 < R ∧ 0 < D ∧
      ∀ {i j l : ℕ} {x t u v y z w : Site} {Y : Finset Site} {L : ℝ},
      Frame ρ ν K i j x t L → Apart (2^i) δ u v Y → 4*R ≤ l → l ≤ 2^i →
      y ∈ Y → z ∈ Y → w ∈ Y → (l:ℝ) ≤ dist y z → (l:ℝ) ≤ dist y w → (l:ℝ) ≤ dist z w →
      Dipole.corr ν (Mark.triple x t u v y z w) ≤ D * L *
        (((2:ℝ)^i)^ρ.val * amp ν i * (l:ℝ)^(-ρ.val))^3 := by
  obtain ⟨M,hM,hdrop,hprep⟩ := prepare ρ hν K hK
  obtain ⟨R,hR,hRM,hRδ⟩ := cutoff M hδ
  obtain ⟨P,hP,hprice⟩ := price ρ hν K hK R hR
  obtain ⟨E,hE,he⟩ := exchange ρ hν K hK
  refine ⟨R, E * (9*P)^3, hR, by positivity, ?_⟩
  intro i j l x t u v y z w Y L hframe h hll hlr hy hz hw hyz hyw hzw
  obtain ⟨k,hk,hk'⟩ := NearLeg.auxiliary_index hR hll
  have hki : k+2 ≤ i := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
    ((Nat.le_mul_of_pos_left _ hR).trans (hk.trans hlr))
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hll
  let m := P * (((2:ℝ)^i)^ρ.val * amp ν i) * (l:ℝ)^(-ρ.val)
  obtain ⟨hb,hw',hd⟩ := hprice hframe.record hl hki hk'
  have hm : 0 < m := (NearLeg.width_pos hν _ _).trans_le hb
  have h9 : m ≤ 9*m := le_mul_of_one_le_left hm.le (by norm_num)
  have hB : Fusion.B ν (2^(k+2)/4) ≤ m := by
    rw [show (2:ℕ)^(k+2) / 4 = 2^k by rw [pow_add]; exact Nat.mul_div_cancel _ (by decide)]
    exact (Long.Range.self_le_dyadicWeight ..).trans hb
  have hij : i+2 ≤ j := (Nat.add_le_add_left (by decide : 2 ≤ 8) _).trans hframe.gap
  have hg := layout hij hM hRM hRδ hδ (by positivity) hk hlr h hy hz hw hyz hyw hzw
  have g := place hframe.gap hframe.remote (Nat.pow_le_pow_right (by decide) hki)
    hg (in_box h hy hz hw)
  have ht := he g hframe hki (hm.trans_le h9) (hw'.trans h9) (hd.trans h9)
    (hdrop _ (by positivity)) (hprep g hframe hki hB hw')
  refine ht.trans_eq ?_
  unfold m
  ring

theorem bound (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) : Bound ρ ν := by
  intro K hK δ hδ
  obtain ⟨R,D,hR,hD,hd⟩ := long ρ hν hK hδ
  obtain ⟨E,_,he⟩ := short ρ hν hK R hR
  refine ⟨max D E,hD.trans_le (le_max_left _ _),?_⟩
  intro i j x t u v L Y hf h l hl hlr y hy z hz w hw hyz hyw hzw
  have hp := amp_pos hν i
  rw [mul_assoc (max D E * _), ← mul_pow]
  rcases le_total (4*R) l with hll | hll
  · exact (hd hf h hll hlr hy hz hw hyz hyw hzw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left D E) hf.pos.le)
        (by positivity))
  · exact (he hf h hl hll hy hz hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right D E) hf.pos.le)
        (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
