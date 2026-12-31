module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Full
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Compare
import Mathlib.Tactic.Linarith

/-! Localize a change to a bounded window even if the common
background extends over an entire half-plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Cell (Seam)
open Strong.Opening (separate_frame)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : H} {N U Z F : Set ℂ}

local notation "𝓜" => planeNet G.net

theorem window_charge (m : Seamless 𝓜) (c : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (v : Vacuum ξ) (hn : IsOpen N) (hu : IsOpen U) (hf : IsOpen F)
    (hb : Bornology.IsBounded F) (hs : Seam 𝓜 (frontier N)) (ht : Seam 𝓜 (frontier F))
    (hi : N ⊆ U) (hd : Disjoint U Z) (hz : Disjoint Z F) (hw : U \ closure N ⊆ F) :
    chargeAt ξ (𝓜 N) (𝓜 U) (𝓜 Z) ≤
      chargeAt ξ (𝓜 (N ∩ F)) (𝓜 (U ∩ F)) (𝓜 F).commutant := by
  have hp := m.planar.locality (show Disjoint N (U \ closure N) from
    Set.disjoint_left.mpr fun _ h h' => h'.2 (subset_closure h))
  have ha := m.planar.locality hd
  rw [gain_join m hn hu hi hs]
  rcases F.eq_empty_or_nonempty with he|he
  · have hh : U \ closure N ⊆ N := hw.trans (by rw [he]; exact empty_subset _)
    have hj : join (𝓜 N) (𝓜 (U \ closure N)) = 𝓜 N :=
      le_antisymm (join_le.mpr ⟨le_rfl,m.planar.isotone hh⟩) (le_join_left ..)
    rw [hj,chargeAt_self]
    exact bot_le
  refine Tip.single_sweep v (m.planar.matrix _ (hu.sdiff isClosed_closure) (hb.subset hw))
    hp (ha.mono (m.planar.isotone hi) le_rfl)
    (ha.mono (m.planar.isotone sdiff_subset) le_rfl) ?_
  refine ⟨exterior_matrix m c hΩ hf hb he,?_,𝓜 (N ∩ F),le_rfl,
    m.planar.isotone inter_subset_left,join_le.mpr ⟨separate_frame m hn hf ht,
      (m.planar.locality hz).trans (le_join_right ..)⟩,?_⟩
  · rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact m.planar.isotone inter_subset_right
  exact join_le.mpr ⟨m.planar.isotone (inter_subset_inter_left _ hi),
    m.planar.isotone (subset_inter sdiff_subset hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
