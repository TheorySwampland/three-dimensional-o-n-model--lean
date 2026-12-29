module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Site
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Round a separated configuration at the physical radius of
the block. Each coordinate converges in that same unit, and
interior points of radius below a quarter use sites in the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Critical.Interaction (radius)
open Model (ball)
open scoped Topology Classical RealInnerProductSpace

variable {n : ℕ} {x : Config 2 n} {ψ : RealTest} {μ : FieldLaw 2} {ε : ℝ}

def center (N : ℕ) (i : Site) : Point 2 := (ball N).val⁻¹ • embed i

def mesh (N : ℕ) : Spacing := ⟨(ball N).val⁻¹,inv_pos.mpr (ball N).property⟩

def grid (N : ℕ) (x : Point 2) := Collision.cell (mesh N) x

theorem distance (N : ℕ) (x : Point 2) : dist (center N (grid N x)) x ≤ (ball N).val⁻¹ :=
  Collision.rounded_dist (mesh N) x

theorem fine : Tendsto (fun N => (ball N).val⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto (fun N => (ball N).val) atTop atTop := by
    refine tendsto_atTop_mono (f := fun N : ℕ => (N:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro N
    change (N:ℝ) ≤ 2*((N:ℝ)+1)
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  exact tendsto_inv_atTop_zero.comp ht

theorem grid_limit (x : Point 2) : Tendsto (fun N => center N (grid N x)) atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (distance · x) fine)

theorem grid_injective (hx : Function.Injective x) :
    ∀ᶠ N in atTop, Function.Injective (grid N ∘ x) := by
  have ht : Tendsto (fun N => center N ∘ grid N ∘ x) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => grid_limit _
  have hu := ht.eventually ((Stress.Fixed.Construction.isOpen_injective_config n).mem_nhds hx)
  exact hu.mono fun N hN => Function.Injective.of_comp hN

theorem grid_box (hx : ∀ j, radius (x j) < 1/4) :
    ∀ᶠ N in atTop, ∀ j, grid N (x j) ∈ box N := by
  filter_upwards [eventually_ge_atTop 3] with N hN j
  have hu := (Collision.norm_le_radius _).trans_lt (hx j)
  have hr : (0:ℝ) < (ball N).val := (ball N).property
  have he := (norm_le_norm_sub_add (center N (grid N (x j))) (x j)).trans
    (add_le_add (show ‖center N (grid N (x j)) - x j‖ ≤ (ball N).val⁻¹ by
      rw [← dist_eq_norm]; exact distance _ _) hu.le)
  rw [center,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),embed_norm] at he
  have hb := mul_le_mul_of_nonneg_left he hr.le
  rw [mul_inv_cancel_left₀ hr.ne',mul_add,mul_inv_cancel₀ hr.ne'] at hb
  apply mem_box_norm.mpr
  refine hb.trans ?_
  change 1 + 2*((N:ℝ)+1) * (1/4) ≤ (N:ℝ)
  linarith only [show (3:ℝ) ≤ N by exact_mod_cast hN]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window
end
