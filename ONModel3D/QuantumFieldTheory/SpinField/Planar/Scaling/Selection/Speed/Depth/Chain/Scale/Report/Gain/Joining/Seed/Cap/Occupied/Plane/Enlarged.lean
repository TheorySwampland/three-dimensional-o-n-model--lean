module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Multiplicity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Charge the fibers of all deleted spherical cells, with the same cubic bound for a fixed enlargement of their neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Finset Spherical
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {V : Finset Site} {v : Site} {b : ℝ} {N H n β : ℕ}

theorem resolution_fiber (hβ : 2 ≤ β) (hN : width N = β^3 * width H)
    (hn : n = resolution H) :
    8*(1/(n:ℝ)) ≤ ((β^3:ℕ):ℝ) * (Recovery.Letter.Bump.mesh N).val := by
  have hp : 0 < β := by omega
  have hg : (Recovery.Letter.Bump.mesh H).val = ((β^3:ℕ):ℝ) * (Recovery.Letter.Bump.mesh N).val := by
    change (width H:ℝ)⁻¹ = ((β^3:ℕ):ℝ)*(width N:ℝ)⁻¹
    rw [hN,Nat.cast_mul,mul_inv_rev,mul_left_comm,mul_inv_cancel₀
      (by positivity : ((β^3:ℕ):ℝ) ≠ 0),mul_one]
  rw [hn,← hg,← resolution_step H]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem enlarged_count (hn : 0 < n) (hV : V ⊆ box N) (hb : b < 1/2)
    (h : ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := N) ⟨x.val,hV x.property⟩‖ +
      (Recovery.Letter.Bump.mesh N).val/2 ≤ b)
    (hβ : 2 ≤ β) (hN : width N = β^3 * width H) (he : n = resolution H)
    (v : Site) (K m R : ℕ) (S : Finset (Atlas.Cell n)) {D : ℝ} (hD : 0 ≤ D)
    (hs : (S.card:ℝ) ≤ D * ((deleted V v K m R).image (assign hn N)).card) :
    ((V.filter fun i => assign hn N i ∈ S).card:ℝ) ≤
      (box (β^3)).card * D * Square.price K m * Energy.volume R :=
  station_count (assign hn N) V v K m R S hD hs
    (fun y _ => fiber hn hV hb h (resolution_fiber hβ hN he) y)

theorem initial_count (hn : 0 < n) (hV : V ⊆ box N) (hb : b < 1/2)
    (h : ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := N) ⟨x.val,hV x.property⟩‖ +
      (Recovery.Letter.Bump.mesh N).val/2 ≤ b)
    (hβ : 2 ≤ β) (hN : width N = β^3 * width H) (he : n = resolution H)
    (v : Site) (K m R : ℕ) :
    let X := deleted V v K m R
    let S := X.image (assign hn N)
    let Y := V.filter fun i => assign hn N i ∈ S
    (S.card:ℝ) ≤ Square.price K m * Energy.volume R ∧
    ((Y \ X).card:ℝ) + X.card ≤ ((box (β^3)).card:ℝ) * Square.price K m * Energy.volume R := by
  intro X S Y
  refine ⟨deleted_price (assign hn N) V v K m R,?_⟩
  have hsub : X ⊆ Y := same_cell (assign hn N) V v K m R (Subset.refl S)
  rw [← Nat.cast_add,card_sdiff_add_card_eq_card hsub]
  simpa only [mul_one] using enlarged_count hn hV hb h hβ hN he v K m R S
    zero_le_one (by rw [one_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
