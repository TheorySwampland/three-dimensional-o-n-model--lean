module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Combine the central strong estimate with terminal readouts
starting at distance l from each of the two fixed endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set Filter MeasureTheory Biarc
open Strong.Hinge (Average Paid Priced)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {ξ : ℝ → H} {B C w l b ε t T r l₀ δ : ℝ}

local notation "𝓜" => planeNet G.net
local notation "ν" => (volume.restrict launch)

theorem Room.total (h : Room w l b) (s : Setting G ξ T C) (hp : Priced (ξ T) 𝓜 l₀ δ C)
    (ht : Duration t) (ht' : t ≤ 1/10^16) (hs : Size l₀ δ r l)
    (hε : 0 ≤ ε) (he : Strong.Estimates (ξ T) 𝓜 48 b ε)
    (hB : 0 ≤ B) (ha : Average (Paid (ξ T) 𝓜 (l/2000) (10^10*b)) B) :
    Tip.Total (ξ T) 𝓜 t w (176*(B+66*ε)+2*10^91*C*weight l) := by
  have hw : w ∈ Biarc.small := ⟨h.scale.1.le,by linarith only [h.scale.2]⟩
  obtain ⟨β,γ,hβ,hm,hi,hu⟩ := regular_bill ht hw hε hB ha
  have hx : -l ∈ Ico (start w) 0 := by
    refine ⟨?_,neg_neg_of_pos h.length.1⟩
    unfold start
    linarith only [h.scale.1,h.length.2]
  obtain ⟨v,hv,hv',hj⟩ := arm_integral ht hw hs s.pos hp hx.2 (by rw [neg_neg])
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  intro e h₁
  refine le_trans (lintegral_mono_ae (g := fun p => ENNReal.ofReal (row γ p) +
    (cost (fun n => v n p) + cost (fun n => v n p))) ?_) ?_
  · filter_upwards [ae_restrict_mem compact_launch.measurableSet,hi,hv] with p h₂ h₃ h₄
    have g : Journey (Frame.origin e h₁) p w t := ⟨rfl,rfl,h.scale,h₂,ht.pos,ht'⟩
    obtain ⟨k,j,hk,hj'⟩ := g.ends
    refine (g.split s hx hk hj' h₄).trans (add_le_add (le_trans ?_ h₃.2.2) le_rfl)
    exact h.enclosed_price g q s.vacuum s.rotations s.circles hε he hβ h₃.1 h₃.2.1
      (stage_open g.old_open g.new_open _ _ _ _) subset_union_left (stage_subset g.mono)
      (fun _ => stage_clearance h g hk hj')
  rw [lintegral_add_left' hm.ennreal_ofReal,lintegral_add_left' hv']
  refine (add_le_add hu (add_le_add hj hj)).trans ?_
  have hn := s.pos
  have hl := weight_pos hs.unit
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
