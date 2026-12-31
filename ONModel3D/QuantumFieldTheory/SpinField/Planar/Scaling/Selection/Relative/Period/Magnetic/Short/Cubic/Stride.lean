module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Word
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! On a commensurable sphere, extract the same cubic energy on each residue class and then interlace the polynomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {p q : ℕ} {T : ℝ}


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "γ" => ((width m:ℝ)^3)

open Network.Flow (Family join)
open Network.Flow.Slot (shrinkBy)
open Network.Flow.Mark (Space Leg word Interior Exterior view radial)
open Free (Fields pins)
open scoped Matrix
local notation "I₃" => EnergyIndex v 3 3
variable {a} {α : ℝ} (u : Fields a α)
    {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "W" => Spin.label u.spectrum u.seed
local notation "H" => u.read M φ
local notation "χ" => u.charge M

open Critical (Spacing)
open Network.Flow.Mark (radial_word scale_scale plain_scale)
open Network.Flow (Item spacing_mul)
variable (d : Spacing) (p₀ l : ℕ)

def wave (n : ℕ) (x : Space J) : I₃ → J :=
  (d.val^3)^(n%p₀) • (transfer M u φ ^ (l*(n/p₀)) *ᵥ
    column M u φ ((radial J d ^ (n%p₀)) x))

theorem wave_zero (x : Space J) :
    wave M u φ d p₀ l 0 x = column M u φ x := by
  simp [wave]

theorem wave_period (hp : 0 < p₀) (x : Space J) :
    wave M u φ d p₀ l p₀ x = transfer M u φ ^ l *ᵥ column M u φ x := by
  simp [wave,Nat.div_self hp]

theorem wave_add (n : ℕ) (x y : Space J) :
    wave M u φ d p₀ l n (x+y) = wave M u φ d p₀ l n x + wave M u φ d p₀ l n y := by
  simp only [wave,map_add,Matrix.mulVec_add,smul_add]

theorem wave_smul (n : ℕ) (c : J) (x : Space J) :
    wave M u φ d p₀ l n (c • x) = c • wave M u φ d p₀ l n x := by
  rw [wave,wave,map_smul,map_smul,Matrix.mulVec_smul,smul_comm]

variable {d p₀ l} (hp : 0 < p₀) (hl : 0 < l) (hd : d.val^p₀ = (width m:ℝ)^l)

private theorem shifted {w : Family} (hw : Interior w) (e : Spacing) :
    Interior (shrinkBy e w) := by
  refine ⟨plain_scale _ hw.1,fun i j hij => hw.2 ?_⟩
  change (Item.scale e (w.2 i)).center = (Item.scale e (w.2 j)).center at hij
  rw [Item.center_scale,Item.center_scale] at hij
  exact smul_right_injective _ e.property.ne' hij

include hp hl hd in
theorem at_ratio (w : Family) (hw : Interior w) (O : Family) (ho : Exterior O) :
    Pole.Component p₀
      (fun n => (d.val^3)^n • view H O ((radial J d^n) (word J w)))
      (fun n => row M u φ O ⬝ᵥ wave M u φ d p₀ l n (word J w)) := by
  refine Pole.interlace hp fun i hi => ?_
  have hL (n : ℕ) : lens d (i+p₀*n) = lens (radix m) (l*n) * lens d i := by
    apply Subtype.ext
    rw [spacing_mul,lens_val,lens_val,lens_val,pow_add,mul_comm,inv_pow,pow_mul,hd,
      ← pow_mul,inv_pow,inv_pow]
    rfl
  have hc (n : ℕ) : (d.val^3)^(i+p₀*n) = (d.val^3)^i * γ^(l*n) := by
    rw [pow_add,pow_right_comm _ 3 (p₀*n),pow_mul,hd,← pow_mul b,pow_right_comm b (l*n) 3]
  have hh := word_component M u φ _ (shifted hw (lens d i)) O ho hl
  have hm := hh.map ((d.val^3)^i • (LinearMap.id : J →ₗ[ℝ] J))
  unfold Pole.stride
  simp only [wave,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hi,zero_add,radial_word,hL,← scale_scale,hc,
    mul_smul,dotProduct_smul]
  simpa only [LinearMap.smul_apply,LinearMap.id_apply,radial_word] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
