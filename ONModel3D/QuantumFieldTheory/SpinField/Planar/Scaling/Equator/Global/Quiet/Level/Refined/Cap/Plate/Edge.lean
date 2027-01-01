module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Atom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a fixed grid the whole edge costs only a finite multiple
of the singleton pair bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate

open Finset
open Refined.Valuation (Cut Grid Strips Separation four four_zero four_swap four_add)
open Refined.Refinement (Ignores gap_x gap_y gap_z)

variable {ι : Type*} [DecidableEq ι] {S U A B : Finset ι}
    {test : ι → ι → Prop} {p : Grid ι} {f : Finset ι → ℝ} {r : ℝ}

open Refined.Boundary (paid Paid band_subset nearby factor)

def width (p : Grid ι) := p.x.last + p.y.last + p.z.last

theorem energy (h : ∀ U A B, Cut test (· ⊆ S) U A B → |four f U A B| ≤ r)
    (hp : ∀ i j, p.separated i j → test i j) (hf : Ignores S f) (hr : 0 ≤ r)
    (X : Finset ι) : |p.energy f X| ≤ factor (width p) * r := by
  have ht (a : Strips ι) (ha : a.gap test) (V : Finset ι) (hv : V ⊆ S) : paid a V f r :=
    fun k => h _ _ _ (a.cut k ha (ok := (· ⊆ S)) (fun h₁ h₂ => h₂.trans h₁) hv)
  have hw : Paid p (X ∩ S) f r :=
    ⟨ht _ (gap_x p hp) _ inter_subset_right,
      fun _ => ht _ (gap_y p hp) _ ((band_subset ..).trans inter_subset_right),
      fun _ _ => ht _ (gap_z p hp) _
        ((band_subset ..).trans ((band_subset ..).trans inter_subset_right))⟩
  rw [← hf.energy p X]
  refine hw.bound (c := (0,0,0)) ?_ hr
  intro i _
  have hx := p.x.bounded i
  have hy := p.y.bounded i
  have hz := p.z.bounded i
  simp only [nearby,width]
  omega

variable [Fintype ι]

def price (p : Grid ι) := 2 * factor (width p) * count ι

omit [DecidableEq ι] in theorem price_nonneg (p : Grid ι) : 0 ≤ price p := by
  have := Boundary.factor_pos (width p)
  unfold price count
  positivity

theorem edge (d : Separation test (fun _ _ => False)) (hr : 0 ≤ r)
    (h : ∀ U i j, Cut test (· ⊆ S) U {i} {j} → |four f U {i} {j}| ≤ r)
    (hp : ∀ i j, p.separated i j → test i j) (hf : Ignores S f) (X : Finset ι) :
    |Valuation.edge (p.energy f) X / 2| ≤ price p * r := by
  have hw := energy (fun U A B e => many d hr h e) hp hf (by unfold count; positivity)
  rw [Valuation.edge_eq,price,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := abs_le.mp (hw X)
  have h₂ := abs_le.mp (hw Xᶜ)
  have h₃ := abs_le.mp (hw ∅)
  have h₄ := abs_le.mp (hw univ)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate
end
