module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Ordinary

/-! Fit both the occupied supports and the required ordinary children in the smaller parent carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Register (support width_real)
open Critical (Spacing)
open Acceleration.Support (Layout)
variable (h : Packet H D)
local notation "v" => r*(1/2+δ)

def Covered (m : ℕ) (Y B : Finset Site) :=
  ∀ x ∈ B, ∃ y ∈ Y, x ∈ Stress.Fixed.Construction.Mesh.Root.Block.tile 0 m y

variable {B : Finset Site} (hY : output m D ⊆ Y) (hB : Covered m Y B)

include g h hY hB in
theorem covers {x : Site} (hx : x ∈ support D ∪ B) :
    ∃ y ∈ Y, ‖Register.fine m r x - r • embed y‖ + (width m:ℝ)⁻¹*(v) ≤ v := by
  suffices ∃ y ∈ Y, ‖Register.fine m r x - r • embed y‖ + (width m:ℝ)⁻¹*u ≤ v by
    obtain ⟨y,hy,he⟩ := this
    exact ⟨y,hy,(add_le_add le_rfl (mul_le_mul_of_nonneg_left g.room
      (inv_pos.mpr (width_real m)).le)).trans he⟩
  rcases mem_union.mp hx with h₀|h₀
  · obtain ⟨X,hX,hx⟩ := mem_biUnion.mp h₀
    obtain ⟨y,hy,he⟩ := g.geometry.stays (h.connected X hX) hx
    exact ⟨y,hY (Register.subset_output m hX hy),he⟩
  obtain ⟨y,hy,he⟩ := hB _ h₀
  obtain ⟨z,hz,hz'⟩ := g.geometry.stays (Register.singleton_connected g.nonneg x)
    (mem_singleton_self x)
  rw [Register.title_singleton,mem_singleton] at hz
  have hy₀ := Stress.Fixed.Construction.Mesh.Root.Block.mem_tile.mp he
  have : z = y := hz.trans hy₀
  exact ⟨z,this.symm ▸ hy,hz'⟩

def whole : Layout F (v) (v) r r (fun _ : Fin 1 => support D ∪ B) Y where
  scale _ := ⟨(width m:ℝ)⁻¹,inv_pos.mpr (width_real m)⟩
  center _ := 0
  small _ := inv_le_one_of_one_le₀ (by
    exact_mod_cast (show 1 ≤ width m from Stress.Fixed.Construction.Mesh.Root.Block.width_pos m))
  period _ := g.period
  inside _ x hx := by
    rw [add_zero]
    exact covers g h hY hB hx
  apart i j hij := (hij (Subsingleton.elim i j)).elim

theorem whole_cost :
    (whole g h hY hB).cost η.val = Real.exp η.val *
      shrinkCost F η (width m:ℝ)⁻¹ ^ (support D ∪ B).card := by
  rw [Layout.cost,Fin.prod_univ_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
