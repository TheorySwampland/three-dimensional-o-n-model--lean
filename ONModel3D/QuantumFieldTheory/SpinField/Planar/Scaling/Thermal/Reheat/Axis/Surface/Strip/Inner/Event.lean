module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Event.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Event

/-! Express the normalized Gram trace of the thermal family as
an ordinary-time torus sum of its eight events. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner

open UniqueCFT.Entropy
open Equator.Loop.Time
open Light.Slab
open Light.Slab.Inner (Family)
open Light.Slab.Inner.Family (event event_time)

variable (β : Length.Band) {n : ℕ} (F : Family n) {T d : ℕ+} {h D E R : ℕ} {τ : ℤ}

private theorem leg_event (hf : F.Fits T d h D E R τ) (hr : 2 ≤ R) (hE : E ≤ h+1)
    (x : ZMod (2*(h+1)) → Flat.Layer n T (2*d)) (i : Chess.Slot) (j : ℤ) :
    leg β F T d h x i j = Strip.Plate.value β (F.event h i j).swap (Flat.swapPath (H := Chess.period 2 h) x) := by
  let V : Fin (h+1) → Flat.Layer n T (2*d) :=
    if i.1 = 0 then (fun k => x k.val) else (fun k => x (-1-k.val))
  let X := Flat.swapPath (H := Chess.period 2 h) x
  let P := F.event h i j
  let U (t : ℤ) := X (t : ZMod T.val) ∘ P.pose.swap.reduce (Chess.period 2 h) (2*d)
  let l := F.start i.2 j
  have hl (t : ℤ) (z : Sweep.Site) (hz : z ∈ (F.probe i.2).region) :
      F.layer T d h V i.2 t z = U t z := Light.Slab.Inner.Family.event_layer F hf hr hE x i j t z hz
  have hread (t w : ℤ) :
      Strip.Plate.read β (F.probe i.2) (F.layer T d h V i.2 t) (F.layer T d h V i.2 w) =
        Strip.Plate.read β (F.probe i.2) (U t) (U w) :=
    Strip.Plate.read_congr β (F.probe i.2) (hl t) (fun z hz => hl w z ((F.probe i.2).sites_subset_region hz))
  have hplain : insertion β F T d h V i.2 j =
      if F.rev i.2 then Strip.Plate.read β (F.probe i.2) (U (l+1)) (U l)
      else Strip.Plate.read β (F.probe i.2) (U l) (U (l+1)) := by
    unfold insertion
    simp only [hread, l]
  have hv : Strip.Plate.value β P.swap X =
      if F.rev i.2 then Strip.Plate.read β P.probe (U (l+1)) (U l) else Strip.Plate.read β P.probe (U l) (U (l+1)) := by
    simp only [Strip.Plate.value, Light.Slab.Plate.Event.swap, U, l, P, event_time, Int.cast_add, Int.cast_one]
    rfl
  rw [hv]
  by_cases hi : i.1 = 0
  · have he : leg β F T d h x i j = insertion β F T d h V i.2 j := by simp only [leg, V, ite_eq_left hi]
    rw [he, hplain]
    simp only [P, event, ite_eq_left hi]
  · have he : leg β F T d h x i j = star (insertion β F T d h V i.2 j) := by simp only [leg, V, ite_eq_right hi]
    rw [he, hplain]
    simp only [P, event, ite_eq_right hi, Strip.Plate.read_conjugate]
    split <;> rfl

/-- The unfiltered Gram cell is the pressure-normalized ordinary-time torus
with the same eight events, including the reflected half. -/
theorem cell_eq (T d : ℕ+) (h D E R : ℕ) (τ : ℤ) (hf : F.Fits T d h D E R τ)
    (hr : 2 ≤ R) (hE : E ≤ h+1) (u : Chess.Slot → ℤ) :
    cell β F T d h u =
      (Real.exp (-(T.val:ℝ)*(2*d.val)*(2*(h+1))*Strip.Flat.pressure β) : ℂ) *
        Light.Slab.Plate.total (Strip.Flat.layer β n (2*d) (Chess.period 2 h))
          (fun x : ZMod T.val → Flat.Layer n (2*d) (Chess.period 2 h) =>
            ∏ i : Chess.Slot, Strip.Plate.value β (F.event h i (u i)) x) := by
  unfold cell
  apply congrArg (fun z : ℂ => _ * z)
  let A (i : Chess.Slot) := F.event h i (u i)
  rw [Strip.Plate.total_swap β (T := T) Finset.univ A]
  rw [Light.Slab.Plate.total, Light.Slab.Plate.total]
  refine Fintype.sum_equiv (Flat.swapPath (H := Chess.period 2 h)) _ _ fun x => ?_
  exact congrArg₂ (· * ·) (Strip.Plate.swapPath_weight β x)
    (Finset.prod_congr rfl fun i _ => leg_event β F hf hr hE x i (u i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner
end
