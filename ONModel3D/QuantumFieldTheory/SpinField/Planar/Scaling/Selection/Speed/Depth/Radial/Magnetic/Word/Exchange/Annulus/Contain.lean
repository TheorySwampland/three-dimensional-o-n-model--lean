module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.District
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both full thin districts lie in the common central region. Lifting the parent costs one tile radius and the displacement of the two centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Survey (extentBox thickness shell Index stop ring)
open Layout (budget diameter inner outer)
open Expense (Position pointKernel)
open Recovery.Layer.Band.Tree (extent combine)
open Selection.Return.Local.Digit.Hole (ancestor)
open Meet.Erase (inputs)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m g j d t H : ℕ} {K : Channel (width m) A}
    {p u x : Site} {a a' : Signal.Mark} {ρ : Spacing}
    {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "c" => Entry.cost 1 j
local notation "D" => (inner m j d p : Set Site)

variable {w w' : List Signal.Mark}
namespace Annulus

local notation "h₀" => thickness 4 j
local notation "h₁" => thickness 4 (j+1)
variable (h : Expense.Record K g j w) (h' : Expense.Record K g (j+1) w')
    (i : Index w) (i' : Index w')
local notation "x₀" => w.get i
local notation "x₁" => w'.get i'
local notation "t₀" => stop m g h₀ (Prod.fst (Prod.snd x₀))
local notation "t₁" => stop m g h₁ (Prod.fst (Prod.snd x₁))
local notation "u₀" => centerAt m g h₀ x₀
local notation "u₁" => centerAt m g h₁ x₁
local notation "d₁" => diameter ρ x₁
local notation "p₁" => Prod.fst x₁

theorem position_of_placed (h : Layout.Placed m 1 j d p) : Position m j d p :=
  ⟨by simpa only [pow_one] using h.room,h.fits.2.2,h.center_le,h.large⟩

theorem enclosed (z : Position m j (diameter ρ a) a.1)
    (hg : 128 ≤ (g:ℝ)*ρ.val) (hd : (g:ℝ)*‖x-a.1‖ ≤ 5*a.2.1) :
    x ∈ inner m j (diameter ρ a) a.1 := by
  apply z.room.within
  have hm : (64:ℝ) ≤ diameter ρ a := by exact_mod_cast z.room.minimum
  have hu : ρ.val*a.2.1 < (diameter ρ a:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [mul_le_mul_of_nonneg_left hd ρ.property.le,
    mul_le_mul_of_nonneg_right hg (norm_nonneg (x-a.1)),hm,hu]

include h' in
theorem fine_inside (z : Position m (j+1) d₁ p₁) (hg : 128 ≤ (g:ℝ)*ρ.val) :
    district m t₁ u₁ h₁ ⊆ inner m (j+1) d₁ p₁ := by
  rw [original]
  intro x hx
  apply enclosed z hg
  exact (Survey.district_distance h'.base h'.positive (Layout.Room.positive _)
      (h'.parcel.gaps.2.2.2 i').1 hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

theorem tile (m : ℕ) (x : Site) :
    ‖x-width m • ancestor m 1 x‖ ≤ (width m:ℝ) := by
  have ht := Block.tile_dist (show x ∈ Block.tile 0 m (ancestor m 1 x)
    from Block.mem_tile.mpr rfl)
  rw [center,zero_add,dist_eq_norm] at ht
  exact ht.trans (Nat.cast_le.mpr (show m ≤ width m by unfold width; omega))

include h h' in
theorem coarse_inside (z : Position m (j+1) d₁ p₁) (hg : 128 ≤ (g:ℝ)*ρ.val)
    (hoff : ‖p₁-width m • x₀.1‖ ≤ 2*(width m:ℝ))
    (hl : width m*x₀.2.1 ≤ x₁.2.1) :
    district m (t₀+1) u₀ h₀ ⊆ inner m (j+1) d₁ p₁ := by
  intro x hx
  rw [raised_mem,original] at hx
  have hr := Survey.district_distance h.base h.positive (Layout.Room.positive _)
    (h.parcel.gaps.2.2.2 i).1 hx
  have hw : (g:ℝ)*width m ≤ x₁.2.1 := by
    have hh : width m*g ≤ x₁.2.1 :=
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Layout.Room.positive _))).trans
        (h'.parcel.gaps.2.2.2 i').1
    rw [mul_comm]
    exact_mod_cast hh
  have hL : (width m:ℝ)*x₀.2.1 ≤ x₁.2.1 := by exact_mod_cast hl
  have hz : ‖x-p₁‖ ≤ (width m:ℝ)+(width m:ℝ)*‖ancestor m 1 x-x₀.1‖+2*width m := by
    refine (norm_sub_le_norm_sub_add_norm_sub x (width m • x₀.1) p₁).trans
      (add_le_add ?_ (by rwa [norm_sub_rev]))
    refine (norm_sub_le_norm_sub_add_norm_sub x (width m • ancestor m 1 x) _).trans
      (add_le_add (tile m x) ?_)
    rw [← smul_sub]
    exact norm_nsmul_le ..
  apply enclosed z hg
  linarith only [hw,hL,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) g),
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (width m))]

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
