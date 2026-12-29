module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Event.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site

/-! # Evaluate the inner Gram cylinder in the ordinary time direction -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Family

open UniqueCFT.Entropy
open Plate (Pose Probe)
open Angular (cellIndex)

variable {n : ℕ} (F : Family n) {T d : ℕ+} {h D E R : ℕ} {τ : ℤ}

private theorem event_layer (hf : F.Fits T d h D E R τ) (hr : 2 ≤ R) (hE : E ≤ h+1)
    (x : ZMod (2*(h+1)) → Flat.Layer n T (2*d)) (i : Chess.Slot) (j t : ℤ)
    (z : Sweep.Site) (hz : z ∈ (F.probe i.2).region) :
    F.layer T d h (if i.1 = 0 then (fun k => x k.val) else (fun k => x (-1-k.val))) i.2 t z =
      Flat.swapPath (H := Chess.period 2 h) x (t : ZMod T.val)
        ((F.event h i j).pose.swap.reduce (Chess.period 2 h) (2*d) z) := by
  have hy₀ := hf.height i.2 z hz
  have hy₁ : |2*(F.pose i.2).atSite z 1 - (h+1:ℤ)| ≤ (E:ℤ)-32*R := by omega
  obtain ⟨hy₂,hy₃⟩ := abs_le.mp hy₁
  have hy : 0 ≤ (F.pose i.2).atSite z 1 ∧ (F.pose i.2).atSite z 1 ≤ h := by omega
  have hindex : ((cellIndex h ((F.pose i.2).atSite z 1)).val : ZMod (2*(h+1))) =
      ((F.pose i.2).atSite z 1 : ZMod (2*(h+1))) := by
    rw [Angular.cellIndex_val hy.2, ← Int.cast_natCast, Int.toNat_of_nonneg hy.1]
  have hrefl : (((((2*(h+1):ℕ):ℤ)-1-(F.pose i.2).atSite z 1:ℤ)) : ZMod (2*(h+1))) =
      -1-((F.pose i.2).atSite z 1 : ZMod (2*(h+1))) := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, Int.cast_one]
  let x' : ZMod (Chess.period 2 h).val → Flat.Layer n T (2*d) := x
  change _ = Flat.swapPath x' (t : ZMod T.val) ((F.event h i j).pose.swap.reduce (Chess.period 2 h) (2*d) z)
  rw [layer, Flat.swapPath_apply, Pose.reduce_apply]
  simp only [Pose.atSite_swap, Equiv.swap_apply_left, Equiv.swap_apply_right, event_y, event_x]
  by_cases hi : i.1 = 0
  · rw [ite_eq_left hi, ite_eq_left hi]
    exact congrArg (fun y : ZMod (2*(h+1)) => x y ((t : ZMod T.val), (F.pose i.2).atSite z 0)) hindex
  · rw [ite_eq_right hi, ite_eq_right hi]
    exact congrArg (fun y : ZMod (2*(h+1)) => x y ((t : ZMod T.val), (F.pose i.2).atSite z 0))
      ((congrArg (-1-·) hindex).trans hrefl.symm)

private theorem leg_event (hf : F.Fits T d h D E R τ) (hr : 2 ≤ R) (hE : E ≤ h+1)
    (x : ZMod (2*(h+1)) → Flat.Layer n T (2*d)) (i : Chess.Slot) (j : ℤ) :
    F.leg T d h x i j = (F.event h i j).swap.value (Flat.swapPath (H := Chess.period 2 h) x) := by
  let V : Fin (h+1) → Flat.Layer n T (2*d) :=
    if i.1 = 0 then (fun k => x k.val) else (fun k => x (-1-k.val))
  let X := Flat.swapPath (H := Chess.period 2 h) x
  let P := F.event h i j
  let U (t : ℤ) := X (t : ZMod T.val) ∘ P.pose.swap.reduce (Chess.period 2 h) (2*d)
  let l := F.start i.2 j
  have hl (t : ℤ) (z : Sweep.Site) (hz : z ∈ (F.probe i.2).region) :
      F.layer T d h V i.2 t z = U t z := F.event_layer hf hr hE x i j t z hz
  have hread (t w : ℤ) :
      (F.probe i.2).read (F.layer T d h V i.2 t) (F.layer T d h V i.2 w) =
        (F.probe i.2).read (U t) (U w) :=
    (F.probe i.2).read_congr (hl t) (fun z hz => hl w z ((F.probe i.2).sites_subset_region hz))
  have hplain : F.insertion T d h V i.2 j =
      if F.rev i.2 then (F.probe i.2).read (U (l+1)) (U l)
      else (F.probe i.2).read (U l) (U (l+1)) := by
    unfold insertion
    simp only [hread, l]
  have hv : P.swap.value X =
      if F.rev i.2 then P.probe.read (U (l+1)) (U l) else P.probe.read (U l) (U (l+1)) := by
    simp only [Plate.Event.value, Plate.Event.swap, U, l, P, event_time, Int.cast_add, Int.cast_one]
    rfl
  rw [hv]
  by_cases hi : i.1 = 0
  · have he : F.leg T d h x i j = F.insertion T d h V i.2 j := by simp only [leg, V, ite_eq_left hi]
    rw [he, hplain]
    simp only [P, event, ite_eq_left hi]
  · have he : F.leg T d h x i j = star (F.insertion T d h V i.2 j) := by simp only [leg, V, ite_eq_right hi]
    rw [he, hplain]
    simp only [P, event, ite_eq_right hi, Probe.read_conjugate]
    split <;> rfl

/-- The unfiltered Gram cell is the pressure-normalized ordinary-time torus
with the same eight events, including the reflected half. -/
theorem cell_eq (T d : ℕ+) (h D E R : ℕ) (τ : ℤ) (hf : F.Fits T d h D E R τ)
    (hr : 2 ≤ R) (hE : E ≤ h+1) (u : Chess.Slot → ℤ) :
    F.cell T d h u =
      (Real.exp (-(T.val:ℝ)*(2*d.val)*(2*(h+1))*Flat.pressure) : ℂ) *
        Plate.total (Flat.layer n (2*d) (Chess.period 2 h))
          (fun x : ZMod T.val → Flat.Layer n (2*d) (Chess.period 2 h) =>
            ∏ i : Chess.Slot, (F.event h i (u i)).value x) := by
  unfold cell
  apply congrArg (fun z : ℂ => _ * z)
  let A (i : Chess.Slot) := F.event h i (u i)
  rw [Plate.Event.total_swap (T := T) Finset.univ A]
  rw [Plate.total, Plate.total]
  refine Fintype.sum_equiv (Flat.swapPath (H := Chess.period 2 h)) _ _ fun x => ?_
  exact congrArg₂ (· * ·) (Flat.swapPath_weight x)
    (Finset.prod_congr rfl fun i _ => F.leg_event hf hr hE x i (u i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Family
end
