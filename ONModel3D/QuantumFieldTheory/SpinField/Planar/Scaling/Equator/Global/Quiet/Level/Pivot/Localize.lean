module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Approx
import Mathlib.Tactic.Linarith

/-! Localize a chamber increment even when the local graph differs
from the previous condition on part of the observed strip. A fixed
removable seam can be discarded before checking the inclusion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Biarc
open Strong.Opening (frameCharge union_net)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {x : H}
    {N U D F K Y E : Set ℂ} {c : ℝ≥0∞}

local notation "𝓜" => planeNet G.net

theorem localize (m : Seamless 𝓜) (v : Vacuum x) (hc : Corner.Circles G)
    (hΩ : ‖G.vacuum‖ = 1) (hn : IsOpen N) (hu : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : IsOpen D) (hf : IsOpen F) (hy : IsOpen Y) (hm : Bornology.IsBounded F)
    (hs : Seam 𝓜 (frontier N)) (hs' : Seam 𝓜 (frontier F)) (he : Seam 𝓜 E)
    (h₁ : N ⊆ U) (h₂ : U ⊆ K) (h₃ : F ⊆ K) (h₄ : U \ closure N ⊆ F)
    (h₅ : D ∩ F ⊆ N) (h₆ : Y ⊆ F) (h₇ : Disjoint D Y)
    (h₈ : (U ∩ F) \ E ⊆ (D ∩ F) ∪ Y)
    (h : Y.Nonempty → frameCharge x 𝓜 D F Y ≤ c) :
    chargeAt x (𝓜 N) (𝓜 U) (𝓜 K).commutant ≤ c := by
  rcases (U \ closure N).eq_empty_or_nonempty with hh|hh
  · have hi : 𝓜 U = 𝓜 N := by
      refine le_antisymm ?_ (m.planar.isotone h₁)
      rw [hs.remove hu hb]
      refine m.planar.isotone fun z hz => interior_subset ?_
      have h' : z ∈ closure N := by
        by_contra hn'
        exact notMem_empty z (hh ▸ (show z ∈ U \ closure N from ⟨hz.1,hn'⟩))
      exact by_contra fun h'' => hz.2 ⟨h',h''⟩
    rw [hi,chargeAt_self]
    exact bot_le
  have ha := exterior_matrix m hc hΩ hf hm (hh.mono h₄)
  refine (enclosed (D := D ∩ F) (E := U ∩ F) v m hn hu hb hf hs hs' ha h₁ h₂ h₃
    (subset_inter h₅ inter_subset_right) Subset.rfl inter_subset_right h₄).trans ?_
  have hi : 𝓜 (U ∩ F) ≤ 𝓜 ((D ∩ F) ∪ Y) := by
    rw [he.remove (hu.inter hf) (hm.subset inter_subset_right)]
    exact m.planar.isotone h₈
  have hz : Apart (𝓜 ((D ∩ F) ∪ Y)) (𝓜 F).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact m.planar.isotone (union_subset inter_subset_right h₆)
  have hl := hz.mono (m.planar.isotone subset_union_left) le_rfl
  refine (chargeAt_le_of_interval v.unit le_rfl hi hl hz).trans ?_
  rcases Y.eq_empty_or_nonempty with hY|hY
  · rw [hY,union_empty,chargeAt_self]
    exact bot_le
  rw [union_net m (hd.inter hf) hy]
  exact (FiniteChain.info_le v.finite v.unit (adjoins x) (m.planar.matrix _ hy (hm.subset h₆))
    (m.planar.locality (h₇.mono_left inter_subset_left)).symm (show Apart (𝓜 F).commutant (𝓜 Y) from anti (m.planar.isotone h₆)).symm hl).trans (h hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
