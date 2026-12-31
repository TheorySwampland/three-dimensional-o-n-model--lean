module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local.Box
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Choose a fixed number of final levels before the parent scale.
Each earlier odd box around an active site then stays in the enlarged
active region, uniformly in the parent scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local

open Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {m q N i : ℕ} {B t r u : ℝ}

structure Reserve (B r t : ℝ) where
  base : 1 < B
  inner : 0 ≤ r
  small : t < 1/2
  cut : ℕ
  pos : 0 < cut
  room : r + (B^cut)⁻¹ ≤ t

theorem reserve (hB : 1 < B) (hr : 0 ≤ r) (hrt : r < t) (ht : t < 1/2) :
    Nonempty (Reserve B r t) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt hB).eventually
    (eventually_ge_atTop (t-r)⁻¹)
  obtain ⟨k,hk,hk'⟩ := (h.and (eventually_gt_atTop 0)).exists
  have hu := one_div_le_one_div_of_le (inv_pos.mpr (sub_pos.mpr hrt)) hk
  rw [one_div,one_div,inv_inv] at hu
  exact ⟨⟨hB,hr,ht,k,hk',by linarith only [hu]⟩⟩

namespace Reserve

variable (b : Reserve B r t)

theorem terminal (h : b.cut ≤ N) : N - b.cut < N := Nat.sub_lt (b.pos.trans_le h) b.pos

theorem margin (h : b.cut ≤ N) (hu : t ≤ u) :
    r + (B^(N-(N-b.cut)))⁻¹ ≤ u := by
  rw [Nat.sub_sub_self h]
  exact b.room.trans hu

theorem width_le (hh : b.cut ≤ N) (hi : i ≤ N - b.cut)
    (hm : (width m:ℝ) = B^N) (hq : (width q:ℝ) = B^i) :
    (width q:ℝ) / width m ≤ t-r := by
  have hB : 0 < B := zero_lt_one.trans b.base
  have hc : 0 < B^b.cut := pow_pos hB _
  have he : B^i * B^b.cut ≤ B^N := by
    rw [← pow_add]
    exact pow_le_pow_right₀ b.base.le (by omega)
  rw [hm,hq]
  refine le_trans (b := (B^b.cut)⁻¹) ?_ (by linarith only [b.room])
  rw [← one_div,div_le_div_iff₀ (pow_pos hB _) hc,one_mul]
  exact he

theorem fits (hh : b.cut ≤ N) (hi : i ≤ N - b.cut)
    (hm : (width m:ℝ) = B^N) (hq : (width q:ℝ) = B^i) :
    radius m r + q ≤ m - border m t :=
  allowance b.inner b.small (b.width_le hh hi hm hq)

end Reserve
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local
end
