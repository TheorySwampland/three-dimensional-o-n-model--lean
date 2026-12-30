module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Order.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Support

/-! Geometry of a corner box. A box contributing to the increment
at a cell and the adjacent spins fit in a single window of that cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset StatisticalMechanics Carrier
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {R d n ℓ t u b : ℕ} {i j v : Site} {S T : Finset Site} {g : Fin 3 → Bool}

theorem window_mono (i : Site) (ht : t ≤ b) : move i (box t) ⊆ move i (box b) :=
  fun _ hj => in_window.mpr fun a => (in_window.mp hj a).trans (by exact_mod_cast ht)

theorem window_box (hi : i ∈ box n) (hb : n+t ≤ R) : move i (box t) ⊆ box R := by
  intro j hj
  refine (box_mem_iff _ _).mpr fun a => ?_
  have h₁ := (box_mem_iff _ _).mp hi a
  have h₂ := abs_le.mp (in_window.mp hj a)
  omega

theorem window_symm (hi : i ∈ move v (box t)) : v ∈ move i (box t) :=
  in_window.mpr fun a => by rw [abs_sub_comm]; exact in_window.mp hi a

theorem window_away (hi : i ∉ box n) (hb : u+t ≤ n) (hj : j ∈ move i (box t)) :
    j ∉ box u := fun he => hi (window_box he hb (window_symm hj))

theorem around_window (hT : T ⊆ move i (box t)) (hj : j ∈ around T) : j ∈ move i (box (t+1)) := by
  obtain ⟨k,hk,hk'⟩ := hj
  refine in_window.mpr fun a => ?_
  have h₁ := abs_le.mp (in_window.mp (hT hk) a)
  have h₂ := hk' a
  rw [abs_le]
  omega

/-- One of the eight rectangles with the same far endpoint. -/
def cornerBox (ℓ : ℕ) (v : Site) (g : Fin 3 → Bool) : Finset Site :=
  cells (v + step g) (v + fun _ => (ℓ:ℤ))

theorem cornerBox_mem (hi : i ∈ cornerBox ℓ v g) (a : Fin 3) :
    v a ≤ i a ∧ i a ≤ v a + ℓ := by
  have ha := mem_cells.mp hi a
  simp only [Pi.add_apply,step] at ha
  split_ifs at ha <;> omega

theorem cornerBox_window (v : Site) (ℓ : ℕ) (g : Fin 3 → Bool) :
    cornerBox ℓ v g ⊆ move v (box ℓ) := by
  intro i hi
  refine in_window.mpr fun a => ?_
  have := cornerBox_mem hi a
  rw [abs_le]
  omega

theorem cornerBox_near (hi : i ∈ cornerBox ℓ v g) :
    cornerBox ℓ v g ⊆ move i (box ℓ) := by
  intro j hj
  refine in_window.mpr fun a => ?_
  have h₁ := cornerBox_mem hi a
  have h₂ := cornerBox_mem hj a
  rw [abs_le]
  omega

/-- Alternate over all lower endpoints and sum over the anchors. -/
def cornerSum (d ℓ : ℕ) (F : Finset Site → ℝ) : ℝ :=
  ∑ v ∈ box d, ∑ g : Fin 3 → Bool, sign g * F (cornerBox ℓ v g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
