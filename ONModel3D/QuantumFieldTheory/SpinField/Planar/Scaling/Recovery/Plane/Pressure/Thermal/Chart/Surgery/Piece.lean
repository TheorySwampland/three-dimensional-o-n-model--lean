module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Surgery.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Unfolding
import Mathlib.Tactic.Linarith

/-! The two networks charge nearly the same pressure for inserting one piece
while all bonds outside the cut are present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Network

open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def SurgeryPiece (G H : Network V E) (cut F : Finset E) : Prop :=
  F.card ≤ 1 ∨ ∃ (r : ℕ), 1 ≤ r ∧
    ∃ (c : Chart G (4*r)) (d : Chart H (4*r)),
      c.Sealed Finset.univ ∧ d.Sealed Finset.univ ∧
      (∀ b, c.edge b ∈ cut ↔ d.edge b ∈ cut) ∧
      (∀ b, c.edge b ∈ cut → c.edge b = d.edge b) ∧
      ∀ e ∈ F, ∃ b, c.edge b = e ∧ b.val ∈ internalBonds (box (r+1))


private theorem sealed_restrict {G : Network V E} {n : ℕ} (c : Chart G n)
    (h : c.Sealed Finset.univ) (A : Finset E) : c.Sealed A :=
  fun e he => h e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp he).2⟩)

theorem surgery_piece {G H : Network V E} {cut A F : Finset E} {C : ℝ}
    (hC : ∀ r : ℕ, 1 ≤ r → Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C)
    (hF : F ⊆ cut) (hA : cutᶜ ⊆ A) (h : SurgeryPiece G H cut F) :
    |(G.value (A ∪ F) - G.value A) - (H.value (A ∪ F) - H.value A)| ≤
      max (2*betaChi) (2*C^2) := by
  rcases h with hcard | ⟨r,hr,c,d,hc,hd,hcut,hmatch,hnear⟩
  · have hβ : betaChi * F.card ≤ betaChi :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) betaChi_pos.le).trans_eq (mul_one _)
    have hG := abs_le.mp ((G.union_bound A F).trans hβ)
    have hH := abs_le.mp ((H.union_bound A F).trans hβ)
    refine le_trans (abs_le.mpr ⟨?_,?_⟩) (le_max_left _ _)
    · linarith only [hG.1,hH.2]
    · linarith only [hG.2,hH.1]
  · have hreadA : c.retained A = d.retained A := c.match_retained d fun b => by
      by_cases hb : c.edge b ∈ cut
      · rw [hmatch b hb]
      · have hb' : d.edge b ∉ cut := fun he => hb ((hcut b).mpr he)
        exact iff_of_true (hA (Finset.mem_compl.mpr hb)) (hA (Finset.mem_compl.mpr hb'))
    have hreadF : c.retained F = d.retained F := c.match_retained d fun b => by
      by_cases hb : c.edge b ∈ cut
      · rw [hmatch b hb]
      · have hb' : d.edge b ∉ cut := fun he => hb ((hcut b).mpr he)
        exact iff_of_false (fun he => hb (hF he)) (fun he => hb' (hF he))
    have hadd : c.add A (c.retained F) = A ∪ F := by
      unfold Chart.add
      rw [c.lift_retained fun e he => by
        obtain ⟨b,hb,_⟩ := hnear e he
        exact ⟨b,hb⟩]
    have hadd' : d.add A (c.retained F) = A ∪ F := by
      rw [hreadF, Chart.add, d.lift_retained]
      intro e he
      obtain ⟨b,hb,_⟩ := hnear e he
      have hbc : c.edge b ∈ cut := by rw [hb]; exact hF he
      exact ⟨b,(hmatch b hbc).symm.trans hb⟩
    have hp := c.compare d A A hr (c.retained_near hnear) (sealed_restrict c hc A)
      (sealed_restrict d hd A) hreadA (hC r hr)
    rw [hadd,hadd'] at hp
    exact hp.trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Network
end
