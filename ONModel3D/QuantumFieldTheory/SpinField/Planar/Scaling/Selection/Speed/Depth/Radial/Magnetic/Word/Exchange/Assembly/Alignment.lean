module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Place both thin arms of one paired atom strictly inside the same outer report. No mixed joint distribution is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis Index)
open Expense (StateSpace Position pointKernel)
open Entry (sample Output)
open Layout (diameter)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j B k : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ρ R : Spacing} {α : ℝ} {a a' : Signal.Mark}
    {w w' : List Signal.Mark}
    {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}

local notation "J" => (j+1)
local notation "S" => box (extentBox m J)
local notation "W" => marks b t j u
local notation "W'" => marks b t J u

structure Alignment (K : Channel (width m) A) (g j : ℕ) (ρ : Spacing)
    (a a' : Signal.Mark) : Prop where
  raised : Raised K g j ρ a a'
  close : ‖a'.1-width m • a.1‖ ≤ 2*(width m:ℝ)
  offset : Station.Distance m (diameter ρ a') a.2.1 a'.2.1
  same : a.2.2 = a'.2.2
  space : ‖a'.1‖ + (a'.2.1:ℝ) + 2*(width m:ℝ) ≤ Layout.smallBox m (j+1)
  large : exp (Real.log (width m)/2*((j+1:ℕ):ℝ)) ≤ diameter ρ a'

theorem Alignment.positive (z : Alignment K g j ρ a a') : 0 < diameter ρ a' :=
  Nat.cast_pos.mp ((exp_pos _).trans_le z.large)

def region (m j : ℕ) (ρ : Spacing) (a' : Signal.Mark) : Set Site :=
  ↑(Layout.outer m j (diameter ρ a') a'.1)

structure Arrangement (K : Channel (width m) A) (g j : ℕ) (ρ : Spacing)
    (w w' : List Signal.Mark) (e : Index w ≃ Index w') : Prop where
  point : ∀ i, Alignment K g j ρ (w.get i) (w'.get (e i))
  separate : Pairwise fun i v => Disjoint (region m (j+1) ρ (w'.get (e i)))
    (region m (j+1) ρ (w'.get (e v)))

variable [Nonempty A]

theorem arrange (hr : Adjust.Geometry F b m g 1 B R ρ α)
    (h : Expense.Record K g j W) (h' : Expense.Record K g J W')
    (hs : Layout.Schedule m 1 R ρ b t J) (hw : Ready α t j u) :
    Arrangement K g j ρ W W' (Rounding.raised b j u) := by
  have hv := Contact.ready_next hw
  have hρ : ρ.val ≤ 1/4 := by linarith only [hr.small,hr.sensor]
  refine ⟨fun i => ?_,fun i v he => ?_⟩
  · let i' := Rounding.raised b j u i
    obtain ⟨hd,hl,hu,hc⟩ := Rounding.aligned hr.width_eq hw i
    have hp := hs.indexed hv i'
    have hwide : 4*diameter ρ ((W').get i') ≤ ((W').get i').2.1 := by
      have hx := (Layout.diameter_le ρ ((W').get i')).trans
        (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))
      exact_mod_cast (by linarith only [hx] :
        4*(diameter ρ ((W').get i'):ℝ) ≤ ((W').get i').2.1)
    exact ⟨Exchange.raised h h' i i' hp hr.gap hd hl,hd,⟨hl,hu,hwide⟩,hc,
      Exchange.margin hr.width_eq (by linarith only [hr.protect]) hv h' i',Exchange.floored hp⟩
  have hd := hs.separate hv hr.spread hr.short
    (l := Rounding.raised b j u i) (n := Rounding.raised b j u v) (fun hx => he ((Rounding.raised b j u).injective hx))
  simpa only [region,Layout.field,pow_one,Finset.disjoint_coe] using hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
