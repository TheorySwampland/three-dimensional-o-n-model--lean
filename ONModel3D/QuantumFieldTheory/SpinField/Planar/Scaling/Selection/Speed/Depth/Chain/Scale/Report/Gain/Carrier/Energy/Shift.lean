module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Overlap.Change

/-! The common likelihood window commutes with translation. Changing
from the shifted layer's window to the full word costs a contrast moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Reference Meet.Reading MeasureTheory StatisticalMechanics
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Meet.Restart
open scoped Classical

variable {A : Type} [MeasurableSpace A] {p q : Letters A}

def sharpen (p q : Letters A) (f : ∀ r, Word A r → ℝ) (r : ℕ) : Word A r → ℝ :=
  Interior.sharp p q (box r) (f r)

variable [MeasurableSingletonClass A]

theorem translated_entries (h : Homogeneous p) (u : Site) (S : Finset Site)
    (x : ↥(move u S) → A) :
    entries p (move u S) x = entries p S (x ∘ moveIndex u S) := by
  have he : Reference.shift u ⁻¹' event S (x ∘ moveIndex u S) = event (move u S) x := by
    ext w
    change (move u S).restrict w ∘ (moveIndex u S) = x ∘ moveIndex u S ↔
      (move u S).restrict w = x
    constructor
    · intro hw
      funext j
      obtain ⟨i, rfl⟩ := (moveIndex u S).surjective j
      exact congrFun hw i
    · intro hw
      exact congrArg (· ∘ moveIndex u S) hw
  change p.toMeasure.real (event (move u S) x) =
    p.toMeasure.real (event S (x ∘ moveIndex u S))
  rw [← he, ← map_measureReal_apply (measurable_shift _) (measurable_event _ _),
    (Layer.shift_preserves h u).map_eq]

theorem sharp_translate (hP : Homogeneous p) (hQ : Homogeneous q) (u : Site) (S : Finset Site)
    (F : (↥S → A) → ℝ) (x : ↥(move u S) → A) :
    Interior.sharp p q (move u S) (fun y => F (y ∘ moveIndex u S)) x =
      Interior.sharp p q S F (x ∘ moveIndex u S) := by
  unfold Interior.sharp Interior.good
  rw [translated_entries hP, translated_entries hQ]

variable [Fintype A]

theorem translated_mean (hP : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    (u : Site) (S : Finset Site) (G : (↥S → A) → ℝ) :
    (table p hp (move u S)).mean (fun x => G (x ∘ moveIndex u S)) = (table p hp S).mean G := by
  let e : (↥(move u S) → A) ≃ (↥S → A) := (moveIndex u S).symm.arrowCongr (Equiv.refl A)
  change (∑ x : ↥(move u S) → A, entries p (move u S) x * G (x ∘ moveIndex u S)) =
    ∑ x : ↥S → A, entries p S x * G x
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change entries p (move u S) x * G (x ∘ moveIndex u S) =
    entries p S (x ∘ moveIndex u S) * G (x ∘ moveIndex u S)
  rw [translated_entries hP]

theorem energy_sharp_change (hP : Homogeneous p) (hQ : Homogeneous q)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    {N r a J k : ℕ} {u : Site} {d : ℝ} (hr : r ≤ N / 16) (hu : u ∈ box (3 * N / 4))
    (hJ : 0 < J) (hd : distance (2 * J) a p q ≤ d) (hk : 0 < k) (f : ∀ r, Word A r → ℝ) :
    (table q hq (box N)).mean (fun x =>
      |Interior.sharp p q (box N) (fun y => f r (energy_word (energy_support hr hu) y)) x -
        sharpen p q f r (energy_word (energy_support hr hu) x)| ^ k) ≤
      (4 * 3 ^ J) * Real.sqrt ((table p hp (box r)).mean (fun x => |f r x| ^ (2 * k))) *
        ((1 + (N : ℝ)) ^ a * d) ^ J := by
  let h := energy_support hr hu
  let F (x : ↥(move u (box r)) → A) := f r (x ∘ moveIndex u (box r))
  have hm : (table p hp (move u (box r))).mean (fun x => |F x| ^ (2 * k)) =
      (table p hp (box r)).mean (fun x => |f r x| ^ (2 * k)) :=
    translated_mean hP hp u (box r) (fun y => |f r y| ^ (2 * k))
  have hs (x : ↥(move u (box r)) → A) :
      Interior.sharp p q (move u (box r)) F x = sharpen p q f r (x ∘ moveIndex u (box r)) :=
    sharp_translate hP hQ u (box r) (f r) x
  have ht := Interior.sharp_change hp hq h hJ hd hk F
  simp_rw [hs, hm] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
