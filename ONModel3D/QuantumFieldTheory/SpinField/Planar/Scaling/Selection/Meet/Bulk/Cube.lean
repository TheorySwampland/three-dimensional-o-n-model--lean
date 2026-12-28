module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Unit
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Use the same cube of translates for a growing insertion and
a fixed local proxy. The middle third is tested and no boundary
site contributes to the root change formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Fisher Finset
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {m n : ℕ}

theorem triple (n : ℕ) : box n ⊆ box (3*n) := by
  intro i hi
  rw [box_mem_iff] at hi ⊢
  intro k
  have := hi k
  omega

def middle (n : ℕ) := (box n).attach.map (includeSite (triple n))

theorem middle_card (n : ℕ) : (middle n).card = (box n).card := by
  rw [middle,card_map,card_attach]

theorem middle_positive (n : ℕ) : (middle n).Nonempty := by
  rw [← card_pos,middle_card]
  exact card_pos.mpr ⟨0,(box_mem_iff 0 n).mpr fun k => by simp⟩

theorem cover (hm : m ≤ n) : Covers (box m) (box (2*n)) (box (3*n)) := by
  intro z hz u hu
  rw [box_mem_iff] at hz hu ⊢
  intro k
  have := hz k
  have := hu k
  rw [Pi.add_apply]
  omega

theorem inside (hm : m ≤ n) : Inside (box m) (box (2*n)) (middle n) := by
  intro i hi u hu
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  change j.val-u ∈ box (2*n)
  rw [box_mem_iff] at hu ⊢
  intro k
  have := (box_mem_iff j.val n).mp j.property k
  have := hu k
  rw [Pi.sub_apply]
  omega

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} (Q : Sample B q) (hk : K.push q = q)

def cube (f : (↥(box n) → A) → ℝ) := unit f (cover le_rfl) Q hk (middle n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
