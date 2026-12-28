module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Retain

/-! Choose the odd product order after the exponent has been
fixed. The scale and the graph-independent constants are still
chosen before the volume, the temperature and the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter XY NonGaussian NearLeg
open Scaling.Collision.Fusion (A B)
open Scaling.Thermal.Length.Ratio
open Arrival (place)

theorem ambient {δ F ρ : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 3) (hδ : 0 < δ) (hF : 1 ≤ F) :
    ∃ J : ℕ, ∃ C > (0:ℝ), ∀ (β : Band) (j : ℕ), J ≤ j →
      let ν := freeState (β:ℝ)
      let s := (2:ℕ)^j
      Charge.Regular (B ν) (-ρ) F s → Ambient β s (box (s/4)) δ C := by
  obtain ⟨m,hm,_,hm',hg'⟩ := exists_order hh 2
  obtain ⟨d,Q,C,hQ,hC,hp⟩ := prices hρ hh m hδ
  obtain ⟨L,K,hk⟩ := exists_scale hg'
  let M := 1 + K * (L:ℝ)^((3-ρ)*(m:ℝ))
  let T := Q^(1/(m:ℝ))
  have hM : 0 < M := by
    have h := hk.pos
    unfold M
    positivity
  have hT : 0 < T := by unfold T; positivity
  have hF' := zero_lt_one.trans_le hF
  refine ⟨max d 2, M * (T * 64 * F)^2 * C, by positivity, ?_⟩
  intro β j hj ν s hr u hu v hv huv
  have hs : 0 < s := by unfold s; positivity
  have hn := Return.Active.band β
  have hb := in_band β.property
  obtain ⟨hpay,hcharge⟩ := hp β j ((le_max_left ..).trans hj)
  obtain ⟨hg,hd⟩ := hcharge (box (s/4)) (Finset.Subset.refl _) u hu v hv huv
  have hA := hn.A_pos hs
  have hw := hn.width_pos ρ j
  have hS := Critical.Cut.box_subset (show s/4 ≤ s by omega)
  filter_upwards [StatisticalMechanics.eventually_subset_box (box (8*s))] with N hN
  have he (x) (hx : x ∈ box (s/4)) : (place N 0 x).val = x :=
    place_zero (hN (Critical.Cut.box_subset (show s/4 ≤ 8*s by omega) hx))
  have ha := place_zero (hN (Finset.mem_sdiff.mp hu).1)
  have hb' := place_zero (hN (Finset.mem_sdiff.mp hv).1)
  refine (finite_second hb.1.le hk (place N 0 u) (place N 0 v) (place N 0) he hs hS
    hm hm' (mul_pos hC hA) hw hQ hpay
    (by rw [ha,hb']; exact hg) (by rw [ha,hb']; exact hd)).trans ?_
  exact Diagonal.normalize hC hT hM (Nat.cast_pos.mpr hs) (Nat.cast_nonneg _) hA hw
    (Diagonal.enough ((le_max_right ..).trans hj)) (Mark.width_same hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell
end
