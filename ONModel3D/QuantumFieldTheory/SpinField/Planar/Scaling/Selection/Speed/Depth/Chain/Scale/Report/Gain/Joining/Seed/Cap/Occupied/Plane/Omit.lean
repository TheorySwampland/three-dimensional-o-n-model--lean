module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Zone.Cover
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The first retained cell domain carries exactly the surviving stations. The pole collar absorbs no extra position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Finset
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Occupied.Mirror (district distant)
open Kelvin (anchor)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F : Frame κ} {U : ℝ} {K m R N n β : ℕ} {i z : Site}
    {V X : Finset Site} {v : Lens.View F (anchor z N) (Kelvin.size m R N).val}

local notation "ρ₀" => Subtype.val (Kelvin.size m R N)
local notation "μ₀" => Recovery.Letter.Bump.mesh
local notation "δ₀" => 2*(Lens.depth F U+1)

open StatisticalMechanics (mem_move)
open Precision.Visit (border)

theorem survives {i : Site} (hi : i ∈ V) :
    i ∉ deleted V z K m R ↔ i-z ∉ box (Square.erase K (m+R+1)) := by
  have he := mem_move (Λ := box (Square.erase K (m+R+1))) z (i-z)
  rw [add_comm z (i-z),sub_add_cancel] at he
  simp only [deleted,mem_inter,hi,true_and,he]

theorem omit_pole (hn : 0 < n) (hU : 0 < U) (hk : δ₀ + (β:ℝ)^3 ≤ K)
    (ht : 60*(1/(n:ℝ)) < (β:ℝ)^3*(μ₀ N).val)
    (v : Lens.View F (anchor z N) ρ₀) {b : ℝ} (hb : b < 1/2)
    (hi : i-z ∉ box (Square.erase K (m+R+1)))
    (hx : ‖Stair.point N i‖ + (μ₀ N).val/2 ≤ b) (X : Finset Site) :
    color hn N X i ∉ poleSet v U n := by
  have hc : QFTInfra.Foundation.radius (Stair.point N i) ≤ 2 := by
    linarith only [sharp (Stair.point N i),hx,hb,
      show 0 < (μ₀ N).val from (μ₀ N).property]
  have hx' : Stair.point N i ∈ district m R z N K := by
    refine distant hi ?_
    change ‖(width N:ℝ) • ((width N:ℝ)⁻¹ • embed i) - embed i‖ ≤ 1/2
    rw [smul_inv_smul₀ (Nat.cast_pos.mpr (width_pos N) : (0:ℝ) < _).ne',sub_self,norm_zero]
    norm_num
  have hd := clearance hU hk ht hx'
  have hy := distance v hc
  have hm := dist_triangle (Atlas.chart Atlas.north (Stair.point N i))
    (color hn N X i).center (-v.axis)
  intro hp
  have he : dist (color hn N X i).center (-v.axis) ≤ Lens.depth F U * ρ₀ + 24*(1/(n:ℝ)) :=
    (mem_filter.mp hp).2
  linarith only [hd,hy,hm,he,distance_color hn N X i]

def marked (hn : 0 < n) (N : ℕ) (X : Finset Site) {c : Point 2} {r : ℝ}
    (v : Lens.View F c r) (U : ℝ) := poleSet v U n ∪ X.image (color hn N X)

local notation "X₀" => deleted V z K m R

theorem exact_sites (hn : 0 < n) (hU : 0 < U) (hk : δ₀ + (β:ℝ)^3 ≤ K)
    (ht : 60*(1/(n:ℝ)) < (β:ℝ)^3*(μ₀ N).val)
    (v : Lens.View F (anchor z N) ρ₀) {b : ℝ} (hb : b < 1/2)
    (hx : ∀ i : ↥V, ‖Stair.point N i.val‖ + (μ₀ N).val/2 ≤ b) :
    (V.filter fun i => color hn N X₀ i ∉ marked hn N X₀ v U) = V \ X₀ := by
  ext i
  rw [mem_filter,mem_sdiff,marked,mem_union,excludes]
  exact ⟨fun h => ⟨h.1,fun he => h.2 (.inr he)⟩,
    fun h => ⟨h.1,not_or.mpr ⟨omit_pole hn hU hk ht v hb ((survives h.1).mp h.2)
      (hx ⟨i,h.1⟩) X₀,h.2⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
