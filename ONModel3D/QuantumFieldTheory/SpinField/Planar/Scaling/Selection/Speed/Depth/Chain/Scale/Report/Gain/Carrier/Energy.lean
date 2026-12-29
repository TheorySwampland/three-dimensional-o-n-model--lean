module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Atom

/-! The truncated sum of translated potentials can be read from the
actual outer word. The retained region contains every small translate
that touches the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Reference Meet.Reading StatisticalMechanics
open Recovery.Letter (Word)
open Meet.Restart
open scoped Classical

variable {A : Type}

theorem energy_support {n r : ℕ} {u : Site} (hr : r ≤ n / 16) (hu : u ∈ box (3 * n / 4)) :
    move u (box r) ⊆ box n :=
  fun _ hi => Critical.Cut.box_subset (by omega : 3 * n / 4 + r ≤ n)
    (translated_box_mem hu hi)

theorem energy_cover {m n r : ℕ} (hm : 3 * m ≤ 2 * n) (hr : r ≤ n / 16) :
    box (m + r) ⊆ box (3 * n / 4) :=
  Critical.Cut.box_subset (by omega)

def energy_word {n r : ℕ} {u : Site} (h : move u (box r) ⊆ box n) (x : Word A n) : Word A r :=
  project h x ∘ moveIndex u (box r)

def energy (layers : ∀ r, Word A r → ℝ) (n : ℕ) (x : Word A n) : ℝ :=
  ∑ r : ↥(range (n / 16 + 1)), ∑ u : ↥(box (3 * n / 4)),
    layers r.val (energy_word (energy_support (Nat.lt_succ_iff.mp (mem_range.mp r.property))
      u.property) x)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}

theorem expand_energy (h : Homogeneous p) (layers : ∀ r, Word A r → ℝ) (n : ℕ) :
    (Hilbert.tests p).expand (box n) (energy layers n) =
      ∑ r ∈ range (n / 16 + 1), ∑ u ∈ box (3 * n / 4), atom h layers r u := by
  let T := Hilbert.tests p
  let a (r : ↥(range (n / 16 + 1))) (u : ↥(box (3 * n / 4))) (x : Word A n) :=
    layers r.val (energy_word (energy_support (Nat.lt_succ_iff.mp (mem_range.mp r.property))
      u.property) x)
  have ha (r : ↥(range (n / 16 + 1))) (u : ↥(box (3 * n / 4))) :
      atom h layers r.val u.val = T.expand (box n) (a r u) := by
    unfold atom
    rw [Layer.translate_expand, Tests.expand_refine T
      (energy_support (Nat.lt_succ_iff.mp (mem_range.mp r.property)) u.property)]
    rfl
  calc
    _ = ∑ r : ↥(range (n / 16 + 1)), ∑ u : ↥(box (3 * n / 4)), T.expand (box n) (a r u) := by
      change T.expand (box n) (fun x => ∑ r, ∑ u, a r u x) = _
      simp only [Tests.expand, sum_smul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r : ↥(range (n / 16 + 1)), ∑ u : ↥(box (3 * n / 4)), atom h layers r.val u.val := by
      simp_rw [ha]
    _ = _ := by
      simp only [sum_coe_sort (box (3 * n / 4))]
      rw [sum_coe_sort (range (n / 16 + 1)) (fun r => ∑ u ∈ box (3 * n / 4), atom h layers r u)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
