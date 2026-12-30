module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Turn.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Block.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Read the common spin as one additional exact record. After the
rotation its density is uniform and it can be dropped. This transfers
the two-block estimate to the probability measure in the field. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Turn

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Prior.Volume (Config)
open Equator.Window.Ramp
open Equator.Prior.Sheet (Thin cube_mono)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open UniqueCFT.Entropy (cmi)
open Block (energy Wing Suppressed pair_cost)

variable {μ : Channel.State} {Λ P S Q : Finset Site} {o : ↥Λ} {f : ↥Λ → ℝ} {B : ℝ}

theorem ghost_cmi (hi : Isolated o f) (hf : 0 ≤ f)
    (hp : P ⊆ Λ) (hs : S ⊆ Λ) (hq : Q ⊆ Λ) (σ : Config) (X : ℝ) :
    cmi (White.H (graphLaw (ghost betaChi_pos.le o hf) σ) X)
      (truth P) (truth (insert o.val S)) (truth Q) =
    Equator.Prior.cmi (ensemble (tilted f)) S P Q := by
  have he (J : Finset Site) (hj : J ⊆ Λ) :
      White.H (graphLaw (ghost betaChi_pos.le o hf) σ) X (truth (insert o.val J)) =
        Equator.Prior.entropy (ensemble (tilted f)) J :=
    (ghost_entropy hi hf (insert_subset o.property hj) (mem_insert_self _ _) σ X).trans
      (entropy_insert hi J)
  rw [cmi,← truth_union,← truth_union,← truth_union,union_insert,insert_union,insert_union,
    union_comm P S,he _ (union_subset hs hp),he _ (union_subset hs hq),
    he _ (union_subset (union_subset hs hp) hq),he _ hs,Equator.Prior.cmi]
  ring

private theorem thin_insert (x : Site) (h : ∀ J ⊆ S, Thin J B) :
    ∀ J ⊆ insert x S, Thin J (B + 450) := by
  intro J hj
  by_cases hx : x ∈ J
  · have he : rect (x,x) = {x} := by
      ext y
      rw [mem_rect,mem_singleton]
      exact ⟨fun h => funext fun i => le_antisymm (h i).2 (h i).1,
        fun h i => by simp [h]⟩
    have hs : J.erase x ⊆ S := fun _ hy =>
      (mem_insert.mp (hj (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have hu := (h _ hs).union (Thin.rectangle (x,x))
    rwa [he,union_comm,singleton_union,insert_erase hx] at hu
  exact (h J fun _ hy => (mem_insert.mp (hj hy)).resolve_left
    fun he => hx (he ▸ hy)).mono (le_add_of_nonneg_right (by norm_num))

theorem pair_field (hμ : IsFreeBoundaryState betaChi μ) (hB : 0 ≤ B) :
    ∃ (e : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℕ in atTop,
      ∀ {Λ : Finset Site} {o : ↥Λ} {f : ↥Λ → ℝ} {m : ℝ} {c d : Site} {P S Q : Finset Site},
      Isolated o f → 0 ≤ f → 0 ≤ m → energy μ m (80*R) ≤ 1 →
      Wing o f m R c → Wing o f m R d → 12*(R:ℝ)+1 < dist c d →
      P ⊆ move c (box R) → Q ⊆ move d (box R) → S ⊆ Λ →
      (∀ J ⊆ S, Thin J B) → Suppressed f R c d (1 / t^e) →
      Equator.Prior.cmi (ensemble (tilted f)) S P Q ≤ 2 * energy μ m (80*R) + C/t := by
  obtain ⟨e,C,hC,h⟩ := pair_cost hμ (show 0 ≤ B+450 by positivity)
  refine ⟨e,C,hC,?_⟩
  filter_upwards [h] with t ht
  filter_upwards [ht] with R hr
  intro Λ o f m c d P S Q hi hf hm he h₁ h₂ hcd hp hq hS hh hs
  have hu := hr hi hf hm he h₁ h₂ hcd hp hq (mem_insert_self _ S)
    (insert_subset o.property hS) (thin_insert _ hh) hs
  rwa [ghost_cmi hi hf (hp.trans ((cube_mono (by omega)).trans h₁.room)) hS
    (hq.trans ((cube_mono (by omega)).trans h₂.room))] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Turn
end
