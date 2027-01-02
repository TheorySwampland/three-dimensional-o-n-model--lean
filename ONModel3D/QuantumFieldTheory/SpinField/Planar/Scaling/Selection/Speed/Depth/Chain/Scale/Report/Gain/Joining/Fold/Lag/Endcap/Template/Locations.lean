module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Leg
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep every small reporting annulus inside the initial box and disjoint from every other template annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Locality (Packed)
open scoped Classical Topology

variable {A I : Type} [Fintype A] [Fintype I]
    {m j n N k : ℕ} {S : Finset Site} {D : Set Site}
    {K : Channel (width m) A} {Q : Model (↥S → A)}
    {B E W r : ℝ}
open Density.Outward (Place Forecast)
open Relay.Layout (domain)
open Relay.Trace.Dilate (layer exact_layer exact_test)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C s d l : ℕ} {p : I → Site} {t t' : ℤ} {x : X}
    {hc : Meet.Mixing.Interior K} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X} {ε H M : ℝ}
local notation "S₀" => domain m (C*n)
local notation "Z₀" => TreeJet.Layout.outer m (2*C*n) (d/16)
local notation "V₀" => TreeJet.Layout.inner m ((C*n)^N) l 0
open Relay.Layout (Placed)
open Survey (Index)

structure Locations (m C n d l : ℕ) (p : I → Site) : Prop where
  positioned : ∀ i, Place m C n d (p i)
  housed : ∀ i, ‖p i‖ + (d:ℝ)/32 ≤ (l:ℝ)/8
  distant : Pairwise fun i i' => (d:ℝ)/16 < ‖p i - p i'‖

variable (a : Locations m C n d l p)
include a

omit [Fintype I] in
theorem Locations.inside (u : Placed m N (C*n) l 0) (i : I) : Z₀ (p i) ⊆ V₀ := by
  intro z hz
  have he := (a.positioned i).wide.fits.limit hz
  have hd : 16*((d/16:ℕ):ℝ) ≤ d := by
    exact_mod_cast Nat.mul_div_le d 16
  apply u.room.within
  rw [sub_zero]
  linarith only [he,hd,a.housed i,norm_le_norm_sub_add z (p i)]

omit [Fintype I] in
theorem Locations.apart : Pairwise fun i i' => Disjoint (↑(Z₀ (p i)) : Set Site) ↑(Z₀ (p i')) := by
  intro i i' hii
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have h₁ := (a.positioned i).wide.fits.limit hz
  have h₂ := (a.positioned i').wide.fits.limit hz'
  have hd : 16*((d/16:ℕ):ℝ) ≤ d := by
    exact_mod_cast Nat.mul_div_le d 16
  have hu := norm_sub_le_norm_sub_add_norm_sub (p i) z (p i')
  rw [norm_sub_rev (p i) z] at hu
  linarith only [hd,hu,h₁,h₂,a.distant hii]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
