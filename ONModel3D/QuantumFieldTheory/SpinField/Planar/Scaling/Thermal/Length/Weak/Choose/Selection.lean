module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Compare

/-! Supply and cost for one common family of first approaches.
The enlarged boxes are paid at their first physical entrance. The
supply counts suffixes which hit their small target before the ghost,
and the ordinary cost reuses the same weights with the field removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Choose

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : Bridge.Graph V E) (S : Finset V) {h : ℝ} (hh : 0 ≤ h)
    (p : V → Site) (a : V) (q : Option V → ℝ) (s t n L : ℕ)

/-- Sum the continuations against the selected prefixes in zero field. -/
def collect (F : Site → Option V → (Option V → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  draw (box (2*s)) (weight s) (fun z => target p z (L*t)) (limit s t n)
    (ghost g S hh) (erase*q) (some a) none F

def income (d : (Option V → ℝ) → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  collect g S hh p a q s t n L (suffix (ghost g S hh) q none (fun z => target p z t) d ε)

def usage {D : Type} (T : Finset D) (P : D → V) : ℝ≥0∞ :=
  collect g S hh p a q s t n L (row (ghost g S hh) T (some ∘ P))

def overhead (s t n L : ℕ) : ℝ :=
  limit s t n + (L:ℝ)^3 * (box t).card * (2*(s:ℝ))^4

def penalty (L : ℕ) : ℝ := 2 * (16 * ((L+1:ℕ):ℝ)^3)

variable {g S p a q s t n L}

theorem supply (hq : 0 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hw : width L * t ≤ s) (hu : n * (8*t) ≤ s) (ha : p a ∉ box (2*s))
    (hedge : ∀ i j, g.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    {d : (Option V → ℝ) → ℝ} (hd : Measurable d) (hm : Antitone d) (ε : ℝ) :
    ENNReal.ofReal (limit s t n) *
      Loss.kept (ghost g S hh) q (some a) none (target p 0 s) d ε ≤
      ENNReal.ofReal (penalty L) * income g S hh p a q s t n L d ε := by
  have h₀ : ∀ i : Option V, i ≠ none → erase i = 1 := by
    rintro (_|y) h
    · exact (h rfl).elim
    rfl
  have hp : 0 ≤ penalty L := by unfold penalty; positivity
  refine draw_lower hq erase_nonneg erase_le h₀ hp (weight_nonneg s) hd hm
    (fun z h => False.elim h) ?_ ?_
  · intro z i h
    cases i with
    | none => exact False.elim h
    | some i => exact Critical.Cut.box_subset (Nat.le_mul_of_pos_left t hL) h
  · intro w h hit
    obtain ⟨v,hv⟩ := stopped_path _ hq h
    exact successful_ge p hs ht hn hL hw hu (crosses ha hedge hv (stopped_valid _ h) hit)

theorem expense {D : Type} (g : Bridge.Graph V E) (S : Finset V) (p : V → Site) (a : V)
    (hq : 0 ≤ q) (hs : 1 ≤ s) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (t : ℕ) (T : Finset D) (P : D → V) :
    usage g S hh p a q s t n L T P ≤ ENNReal.ofReal (overhead s t n L) *
      ENNReal.ofReal (∑ i ∈ T, response g (q ∘ some) a (P i)) := by
  have hb := draw_upper (ghost g S hh) (mul_nonneg erase_nonneg hq) (some a) none
    (weight_nonneg s) (A := fun z => target p z (L*t)) (Q := limit s t n) (Z := box (2*s))
    (admitted_le p hs hn hL t) T (some ∘ P)
  simpa only [Function.comp_apply,response_erase,usage,collect,overhead] using hb

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
