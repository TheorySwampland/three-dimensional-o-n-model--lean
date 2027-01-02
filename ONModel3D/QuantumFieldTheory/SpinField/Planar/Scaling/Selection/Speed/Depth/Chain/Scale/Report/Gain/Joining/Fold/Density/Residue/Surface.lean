module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Turn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sensor mark is odd under the joint reversal. The first harmonic gives a pointwise estimate at any exterior wall containing its original sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Critical Reference Filter Finset Real MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open Mesh.Root.Block (width width_pos center)
open Survey (Index span thickness shell referenceMass surface centerMark)
open Contact (Parcel)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Equator.Window.Ramp.Budget.Trial.Relay (turn FirstRate)
open Chain.Scale.Report.Gain.Trace (half flips_covariant)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j L n : ℕ} {ν : State}
    {P : Sensor (A × Tag.Bits) 0 L} {K : Channel (width m) (A × Tag.Bits)}
    {β : Group3 →* Equiv.Perm A} {w : List Signal.Mark}
    {α C W M ζ : ℝ}
local notation "Ω" => SpinConfiguration 2
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀

theorem odd (h : Covariant (bits β) (reader P)) (i : Fin 2) (σ : Ω) :
    centerMark P Tag.mark i (turn (-1) σ) = -centerMark P Tag.mark i σ := by
  have hh := flips_covariant h
  have hm (z : A × Tag.Bits) : Tag.mark i (bits β half z) = -Tag.mark i z := by
    have he := Expense.Marked.tagged β 1 half rfl i z
    change 1 * Tag.mark i (bits β half z) = (-1:ℝ) * (1 * Tag.mark i z) at he
    simpa only [one_mul,neg_one_mul] using he
  change (∑ z, (P.read (turn (-1) σ) 0).mass z * Tag.mark i z) =
    -(∑ z, (P.read σ 0).mass z * Tag.mark i z)
  rw [← sum_neg_distrib]
  symm
  exact Fintype.sum_equiv (bits β half) _ _ (fun z => by rw [hh,hm,mul_neg])

private theorem move (S : Finset Site) : StatisticalMechanics.move 0 S = S := by
  ext x
  simpa only [zero_add] using StatisticalMechanics.mem_move (Λ := S) 0 x

theorem on_wall (hν : IsFreeBoundaryState betaChi ν) (h : Covariant (bits β) (reader P))
    (hL : L ≤ n) (hW : FirstRate ν 0 L n W) (h₀ : 0 ≤ W) (i : Fin 2) (σ : Ω) :
    |gibbsAverage (box n) (centerMark P Tag.mark i) σ| ≤ 2 * (W*leg ν n/leg ν L) := by
  have hx := Survey.center_test P Tag.mark (fun a x => (Tag.abs_mark a x).le) i
  have hd := Survey.center_local P Tag.mark i
  rw [← move (box L)] at hd
  have ht := Expense.wall_charge hν hL hW ⟨hx.1,1,hx.2⟩ hd (odd h i) σ
  rw [move] at ht
  have he : Test (fun τ => |centerMark P Tag.mark i τ|) 1 :=
    ⟨hx.1.abs,fun τ => (abs_abs _).trans_le (hx.2 τ)⟩
  have hu := he.mean (StatisticalMechanics.updateLaw betaChi (box n) σ).toMeasure
  have hl := leg_pos hν L
  have hn := leg_pos hν n
  exact ht.trans (mul_le_of_le_one_right (by positivity) ((le_abs_self _).trans hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
