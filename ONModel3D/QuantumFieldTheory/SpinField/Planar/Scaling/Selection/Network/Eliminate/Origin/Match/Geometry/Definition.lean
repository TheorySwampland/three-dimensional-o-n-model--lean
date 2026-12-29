module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Nets
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Design

/-! A fixed grid of annular report centers, with neither rotation nor shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Critical QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

def net {k : ℕ} (hk : 4 ≤ (k:ℝ)) (D : ℝ) {ℓ : ℝ} (hs : 4*(k:ℝ) ≤ ℓ) : Nets where
  k := k
  hk := hk
  D := D
  length _ := ℓ
  wide _ := hs
  width := ℓ
  covers _ := le_rfl

def phase : Nets.Sample :=
  let side : Height.Ordered := ((0,(0,fun _ => ⟨0,by norm_num⟩)),fun _ => ⟨0,by norm_num⟩)
  (1,side,side)

theorem point_phase {k : ℕ} (hk : 4 ≤ (k:ℝ)) (D : ℝ) {ℓ : ℝ} (hs : 4*(k:ℝ) ≤ ℓ)
    (b : Bool) (z : Site) :
    (net hk D hs).point phase (b,z) = (ℓ/k) • Grid.embed z := by
  have h (b : Bool) : (Nets.side phase b).1.1 = 0 := by cases b <;> rfl
  rw [Nets.point,Frame.position,h,zero_add]
  change (ℓ/k) • Grid.turn 1 (Root.embed z) = _
  rfl

/-- Indices whose sup-norm lies between the two fixed annular thresholds. -/
def labels (M : ℝ) (k : ℕ) : Finset Site :=
  (box ⌈50*(M*k)⌉₊).filter fun z => 5*(M*k) ≤ ‖z‖ ∧ ‖z‖ ≤ 50*(M*k)

theorem mem_labels {M : ℝ} {k : ℕ} {z : Site} :
    z ∈ labels M k ↔ 5*(M*k) ≤ ‖z‖ ∧ ‖z‖ ≤ 50*(M*k) := by
  rw [labels,Finset.mem_filter,mem_box_norm]
  exact ⟨And.right,fun h => ⟨h.2.trans (Nat.le_ceil _),h⟩⟩

def label (M : ℝ) (k : ℕ) (i : ↥(labels M k)) : Nets.Label := (false,i.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
