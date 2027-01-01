module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Annular

/-! Enclose even the complete input of the physical experiments in
a single box whose size is independent of the retained tone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Critical Finset Meet Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local
open Letter.Period.Magnetic.Short (snap)
open Seed (Stencil)
open Smooth.Grid (point point_snap_dist mesh)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g k H q D j : ℕ} {K : Channel (width m) A}
local notation "b" => (width m:ℝ)


open QFTInfra.Foundation (Point radius)

theorem snapped (hb : 1 < b) {y : Point 2} (hy : radius y ≤ 9*b) :
    ‖Smooth.Grid.snap (width m) j y‖ ≤ (1+9*b) * b^j := by
  have hp := pow_pos (zero_lt_one.trans hb) j
  let a : Spacing := ⟨(b^j)⁻¹,inv_pos.mpr hp⟩
  have ht : Smooth.Grid.snap (width m) j y = Collision.cell a y := by
    funext i
    simp only [Smooth.Grid.snap,Collision.cell,a,div_inv_eq_mul,mul_comm]
  rw [ht]
  have hc := Signal.bound a hy
  have he : Signal.limit a b ≤ (1 + 9*width m) * width m^j := by
    refine Nat.ceil_le.mpr ?_
    change ((b^j)⁻¹ + 9*b)/(b^j)⁻¹ ≤ _
    push_cast
    rw [div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (add_le_add (inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)) le_rfl) hp.le
  refine (mem_box_norm.mp hc).trans ?_
  exact_mod_cast he

def extentBox (m j : ℕ) := (1 + 11*width m) * width m^j

theorem enclosed (hc : Mixing.Interior K) (hb : 1 < b) (hg : 0 < g)
    (u : Stencil q) (hx : ∀ i, radius (u.x i) ≤ 9*b) (hd : ∀ i, (u.d i).val ≤ b)
    (ha : Admissible m g k D (thickness 4 j) (u.order m j)) :
    sites K (shell m g (thickness 4 j)) (u.order m j) ⊆ box (extentBox m j) := by
  intro x hx'
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx'
  have hs := support_width hc (by exact_mod_cast hb) hg ha.2.1 (ha.2.2.2 i).1 hi
  obtain ⟨v,hv⟩ := List.mem_ofFn.mp (List.get_mem (u.order m j) i)
  rw [← hv] at hs
  have h₁ : ‖Smooth.Grid.snap (width m) j (u.x v)‖ ≤ (1+9*b)*b^j := snapped hb (hx v)
  have h₂ := (Nat.floor_le (mul_nonneg (pow_pos (zero_lt_one.trans hb) j).le
    (u.d v).property.le)).trans (mul_le_mul_of_nonneg_left (hd v) (by positivity))
  change ‖x‖ ≤ ‖Smooth.Grid.snap (width m) j (u.x v)‖ + 2*(⌊b^j*(u.d v).val⌋₊:ℝ) at hs
  apply mem_box_norm.mpr
  unfold extentBox
  push_cast
  linarith only [h₁,h₂,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
