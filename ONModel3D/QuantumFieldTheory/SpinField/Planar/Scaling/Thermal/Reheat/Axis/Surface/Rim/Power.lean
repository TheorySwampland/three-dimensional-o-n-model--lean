module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Alternative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rule
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common power law for all the row entropies. The exterior
prediction and the first half-disk estimate are needed only for
each fixed row. Uniformity enters through the slit comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Rim hiding wide slit

variable {C d κ α : ℝ}

theorem large_power (b : Sheet.Block) (h : Amplitude) (a : Panels C d)
    (hk : 1/8 ≤ κ) (hκ : κ < 1) (hα : α < 1) :
    ∃ t B : ℝ, 0 < t ∧ 0 ≤ B ∧ ∀ (β : Length.Band) (r y : ℝ), 0 < r → 0 < y → y ≤ t*r →
      G (entropy β) r (κ*r) y ≤ B*(y/r)^α := by
  let l := (1-κ)/2
  have hl : l ∈ Ioc (0:ℝ) (1/2) := by
    unfold l
    exact ⟨by linarith only [hκ],by linarith only [hk]⟩
  have hp := hl.1
  choose k hK hh using half a
  refine Rate.family (s := entropy) (m := fun _ => siteBound) (k := k)
    (c := l/8) (C := 40960/l^2*400) (δ := min (1/8000) (l^2/4096))
    strip (fun β => (partition β).exterior) exterior entropy_reflection hK hh ?_ hk hκ
    (by positivity) (by linarith only [hl.2]) (by positivity) (by positivity) ?_ hα
  · intro β q hq hu
    obtain ⟨D,hD,hw⟩ := slit b h hq hu
    exact ⟨D,hD,hw β⟩
  intro q hq hu
  obtain ⟨D,hD,hw⟩ := slit b h hq (hu.trans (min_le_left ..))
  refine ⟨max D (32 * |siteBound|),hD.trans (le_max_left ..),fun β => ?_⟩
  exact expansion (strip β) (motion (strip β) (partition β).exterior (entropy_reflection β))
    hl (by unfold l; ring) hq hu hD (hw β) (le_max_left ..) (le_max_right ..)

theorem power (b : Sheet.Block) (h : Amplitude) (a : Panels C d)
    (hk : 0 < κ) (hκ : κ < 1) (hα : α < 1) :
    ∃ t B : ℝ, 0 < t ∧ 0 ≤ B ∧ ∀ (β : Length.Band) (r y : ℝ), 0 < r → 0 < y → y ≤ t*r →
      G (entropy β) r (κ*r) y ≤ B*(y/r)^α := by
  rcases le_total (1/8) κ with h' | h'
  · exact large_power b h a h' hκ hα
  obtain ⟨t,K,ht,hK,hb⟩ := large_power b h a le_rfl (by norm_num) hα
  refine ⟨min t 1,K,lt_min ht one_pos,hK,fun β r y hr hy hty => ?_⟩
  have ha : y ≤ t*r := hty.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have he : y ≤ r := hty.trans (mul_le_of_le_one_left hr.le (min_le_right _ _))
  exact (ordered (strip β) (partition β).exterior r (κ*r) (1/8*r) y y hr
    (mul_pos hk hr) (mul_le_mul_of_nonneg_right h' hr.le)
    (mul_le_of_le_one_left hr.le (by norm_num)) hy le_rfl he).trans (hb β r y hr hy ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim
end
