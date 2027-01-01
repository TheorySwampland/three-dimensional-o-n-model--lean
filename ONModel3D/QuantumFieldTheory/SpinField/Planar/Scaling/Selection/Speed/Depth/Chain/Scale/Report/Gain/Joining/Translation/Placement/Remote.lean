module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Intersection
import Mathlib.Tactic.Linarith

/-! A projected cap at distance beyond the central box does not use a single spin in any central tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

open Spherical.Atlas
variable {s : Resolution} {z x : Point 2} {i : Fin (s.count m)} {d : Spacing} {c ε : ℝ}

variable {Δ : ℝ} {j : Fin (s.count m)}
    {v w : Cell μ U (Recovery.Smooth.Exterior.outside (margin m))}
    {q n : ℕ} {L : Finset Index} {y y' : Site} {a : Spacing}

open Planar.Recovery (location)

def Beyond (s : Resolution) (m N : ℕ) (i : Fin (s.count m)) (d : Spacing) (z : Point 2) :=
  s.room m + 2 * ((N:ℝ)+1) / d.val ≤ dist (s.center m i) (embed z)

theorem Beyond.clear (h : Beyond s m N i d z) (hn : margin m ≤ N+1) : Clear s m i d z := by
  have he : (margin m:ℝ) ≤ N+1 := by exact_mod_cast hn
  exact le_trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he zero_le_two) d.property.le)) h

theorem Beyond.bound (h : Beyond s m N i d z) (hx : x ∈ s.cap m i) :
    (N:ℝ)+1 ≤ ‖d.val • (x-z)‖ := by
  have hh := h.trans (dist_triangle (s.center m i) (embed x) (embed z))
  have hl : dist (s.center m i) (embed x) < s.room m := (dist_comm ..).trans_lt hx
  have he : 2*((N:ℝ)+1)/d.val ≤ 2*‖x-z‖ := by linarith only [hh,hl,embed_dist x z]
  rw [div_le_iff₀ d.property] at he
  rw [norm_smul,Real.norm_of_nonneg d.property.le]
  linarith only [he]

theorem Beyond.remote (h : Beyond s m N i d z) (hv : At s m i d z Δ v)
    {ξ : Site} (he : ξ ∈ points q n y v.image L a) :
    (N:ℝ)+1 ≤ ‖location (pixelMesh q a) ξ‖ := by
  obtain ⟨x,hx,eq⟩ := hv.cap he
  rw [eq]
  exact h.bound hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
