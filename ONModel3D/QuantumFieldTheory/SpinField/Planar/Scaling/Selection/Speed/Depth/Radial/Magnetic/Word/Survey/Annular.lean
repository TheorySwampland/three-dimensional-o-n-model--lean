module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Spread

/-! A single starting depth for all moving stencils with the
one-third lower bound. The interaction cutoff may track the
full diameter of the support box. -/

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


open Magnetic.Word.Cross (gap)
open Recovery.Layer.Band.Tree (extent width_extent)

theorem annular (hb : 1 < b) (hD : 0 < D) (k : ℕ) {ε : ℝ} (hε : 16 ≤ (g:ℝ)*ε) :
    ∀ᶠ j : ℕ in atTop, ∀ q : ℕ, ∀ u : Stencil q, u.Separate ε →
      (∀ i, b^(-(j:ℝ)/3) ≤ (u.d i).val) →
        Admissible m g k (D*width m^j) (thickness 4 j) (u.order m j) := by
  have hg : 0 < g := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    norm_num at hε
  have h₁ := quartic_gap (4*k+3) 17
  rw [show 4*k+3+1 = 4*(k+1) by ring] at h₁
  filter_upwards [third_room hb D g,h₁] with j hj hh q u hu hr
  let H := thickness 4 j
  have hl : 0 < H := pow_pos (Nat.zero_lt_one.trans_le (le_max_left 1 j)) _
  have ha := fun i => third_fit hb hD hg (hj _ (hr i))
  have hd (i) : (g:ℝ) ≤ b^j * (u.d i).val := by
    have h₀ : 0 < width m := by exact_mod_cast (zero_lt_one.trans hb)
    refine le_trans ?_ (Nat.floor_le (mul_nonneg (by positivity) (u.d i).property.le))
    exact_mod_cast (Nat.le_mul_of_pos_right g hl).trans
      ((Nat.le_mul_of_pos_left _ h₀).trans (ha i).1)
  have h₂ : 17 ≤ gap k H := (Nat.le_mul_of_pos_right _ (pow_pos
    (Nat.zero_lt_one.trans_le (le_max_left 1 j)) 2)).trans hh
  refine ⟨h₂,hl,spread hb hε u hu hd,fun i => ?_⟩
  obtain ⟨v,hv⟩ := List.mem_ofFn.mp (List.get_mem (u.order m j) i)
  rw [← hv]
  refine ⟨(ha v).1,?_⟩
  rw [width_extent]
  exact (ha v).2.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < gap k H))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
