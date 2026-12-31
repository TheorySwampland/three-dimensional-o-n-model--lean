module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Quartic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Gap

/-! For each fixed stencil the quartic schedule eventually
matches all lower bounds on widths and on coarse gaps. The common
aperture may be chosen before seeing the stencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Critical Finset Meet Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local
open Letter.Period.Magnetic.Short (snap)
open Seed (Stencil)
open scoped Classical Topology
variable {A : Type} [Fintype A] {m g k L q : ℕ} {K : Channel (width m) A}
local notation "b" => (width m:ℝ)

open Recovery.Layer.Band.Tree (combine extent width_extent)
open Digit.Hole (residue residue_mem radius_extent ancestor)
variable {w : List Signal.Mark} {D J : ℕ}
local notation "Y" => shell m g L

open Magnetic.Word.Cross (gap)

def Admissible (m g k D L : ℕ) (w : List Signal.Mark) :=
  17 ≤ gap k L ∧ 0 < L ∧ Spaced g w ∧
  ∀ i : Index w, width m * (g*L) ≤ (w.get i).2.1 ∧
    2 * Nat.sqrt D ≤ gap k L * width (extent m (stop m g L (w.get i).2.1))

theorem admissible (hb : 1 < b) (k D : ℕ) {ε : ℝ} (hε : 8 ≤ (g:ℝ)*ε)
    (s : Stencil q) (h : s.Separate ε) :
    ∀ᶠ j in atTop, Admissible m g k (D*width m^j) (thickness 4 j) (s.order m j) := by
  have hg : 0 < g := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    norm_num at hε
  have h₀ : ∀ᶠ j in atTop, ∀ i, width m * (g*thickness 4 j) ≤ ⌊b^j*(s.d i).val⌋₊ :=
    eventually_all.mpr fun i => fits (s.d i).property hb g 4
  have h₁ : ∀ᶠ j in atTop, ∀ i, ∀ W : ℕ,
      ⌊b^j*(s.d i).val⌋₊ < W * width m * (g*thickness 4 j) →
      2 * Nat.sqrt (D*width m^j) ≤ gap k (thickness 4 j) * W :=
    eventually_all.mpr fun i => quartic_room hb D g (s.d i).property k
  have h₂ := quartic_gap (4*k+3) 17
  rw [show 4*k+3+1 = 4*(k+1) by ring] at h₂
  filter_upwards [spaced hb hε s h,h₀,h₁,h₂] with j hs ha hd hn
  let l := thickness 4 j
  have hl : 0 < l := pow_pos ((by decide : 0 < 1).trans_le (le_max_left ..)) _
  have hu : 17 ≤ gap k l := (Nat.le_mul_of_pos_right _ (pow_pos
    ((by decide : 0 < 1).trans_le (le_max_left 1 j)) 2)).trans hn
  refine ⟨hu,hl,hs,fun i => ?_⟩
  have hm := List.get_mem (s.order m j) i
  obtain ⟨v,hv⟩ := List.mem_ofFn.mp hm
  rw [← hv]
  let n := ⌊b^j*(s.d v).val⌋₊
  let t := stop m g l n
  refine ⟨ha v,?_⟩
  rw [width_extent]
  have he : n < width m ^ (t+1+1) * (g*l) :=
    (dimensions (by exact_mod_cast hb) hg hl (ha v)).2
  rw [pow_succ] at he
  exact hd v _ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
