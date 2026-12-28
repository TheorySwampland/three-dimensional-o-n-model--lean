module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Reveal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Wall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The noiseless arm and a scale comparison suffice for a local sixteenth moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord)
open Thermal.Dose (arm)

variable {Λ : Finset Site} {β C ν : ℝ} {G : ℕ → ℝ} {R : ℕ} {x : ↥Λ}
    {ι : Type} [Fintype ι] {A : Bridge.Channel ↥Λ ι}

private theorem individual (h : Profile G C ν)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) (k : ι) {r : ℕ} (hr : r ≤ R) :
    A.amp k ≤ 1 ∧ A.amp k ≤ G r := by
  have hh : A.amp k^2 ≤ Profile.precision G C ν R :=
    (single_le_sum (s := univ.filter (fun j => A.atSite j = A.atSite k))
      (f := fun j => A.amp j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_filter.mpr ⟨mem_univ k, rfl⟩)).trans (hs (A.atSite k))
  exact ⟨(le_abs_self _).trans (abs_le_one_iff_mul_self_le_one.mpr
      ((sq _).symm.le.trans (hh.trans (h.precision_le_one R)))),
    (le_abs_self _).trans (le_of_sq_le_sq (by rw [sq_abs]; exact hh.trans (h.precision_cap hr)) (h.pos _).le)⟩

private theorem collect (h : Profile G C ν)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) (z : Site) :
    ∑ k ∈ univ.filter (fun k => (A.atSite k).val = z), A.amp k^2 ≤ Profile.precision G C ν R := by
  by_cases hz : z ∈ Λ
  · simpa only [Subtype.ext_iff] using hs ⟨z,hz⟩
  have he : ∀ k, (A.atSite k).val ≠ z := fun k h => hz (h ▸ (A.atSite k).property)
  simpa [he] using (h.precision_pos R).le

theorem budget (hβ : β ∈ Set.Icc 0 betaChi) (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (A : Bridge.Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hn : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) :
    (frame A D ξ).Budget (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure G (4*C) x R where
  one := by linarith only [h.one]
  initial := h.initial
  pos t _ := h.pos t
  bound t _ := h.half t
  wall y t ht := by
    change gap x.val y.val + t ≤ R at ht
    exact wall A D ξ hβ (ha t) ((move_inside (by omega : gap x.val y.val + (t+1) ≤ R+1)).trans hn)
      (fun z hz h' => hD z hz (move_inside ht h'))
  amp y t ht k hk := by
    have hh := individual h hs k (r := (frame A D ξ).d y ((frame A D ξ).site k)/4)
      (by omega)
    exact ⟨hA k,hh⟩
  charge y t ht := by
    have he := h.charge (h.precision_pos R).le (collect h hs) y.val t
    exact (mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one price_nonneg)).trans
      (h.spent (by omega : t ≤ R))

/-- One direction of one spin, after arbitrary exact pins outside a cube.
At each site only the sum of the precisions of all Gaussian reports matters. -/
theorem single (hβ : β ∈ Set.Icc 0 betaChi) (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (A : Bridge.Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hn : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) (i : Fin 2) :
    moment (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) 16 ≤ (4*C * G R)^16 := by
  have he := (budget hβ h ha A D ξ hn hD hA hs).single univ i
  rw [table_eq] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
