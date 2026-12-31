module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Translate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Shift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Align the sampling sites with an exact integer time axis and
an even transverse lattice translation. The adjusted sites approach
the same continuum points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening

open Filter MeasureTheory StatisticalMechanics NonGaussian Critical Metric
open Planar.Stress (position)
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Equator.Loop.Time.Light.Plane (count)
open Axis.Purity.Insert (Grid Location lift)
open Axis.Purity.Insert.Rotation (turn turned)
open Planar.Recovery.Plane.Cone.Position (offset)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin
open Stiffness.Markov (reindex)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {a b s : ℝ} {q p : ℕ → ℕ} {y : Location}

def At (q : ℕ → ℕ) (s : ℝ) : Prop :=
  Tendsto (fun i => (g.a i).val * (q i:ℝ)) atTop (𝓝 s)

def span (t : ℕ → ℝ) (a : ℝ) (i : ℕ) := 2 * count t a i

theorem span_at (ha : 0 ≤ a) : At g (span t a) a := by
  have h := tendsto_pi_nhds.mp (g.track_time ha) 0
  simpa only [At,span,position,lift,Pi.smul_apply,QFTInfra.CFT.axis,Pi.single_eq_same,
    smul_eq_mul,mul_one,Int.cast_natCast] using h

variable {g}

theorem At.add (hp : At g p a) (hq : At g q b) :
    At g (fun i => p i + q i) (a+b) := by
  unfold At at *
  simpa only [Nat.cast_add,mul_add] using hp.add hq

theorem At.lt (hp : At g p a) (hq : At g q b) (h : a < b) :
    ∀ᶠ i in atTop, p i < q i := by
  unfold At at hp hq
  filter_upwards [hp.eventually_lt hq h] with i hi
  exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (g.a i).property).mp hi)

theorem At.sub (hp : At g p a) (hq : At g q b) (h : b < a) :
    At g (fun i => p i - q i) (a-b) := by
  have he := hq.lt hp h
  unfold At at *
  refine (hp.sub hq).congr' ?_
  filter_upwards [he] with i hi
  rw [Nat.cast_sub hi.le,mul_sub]

theorem At.ratio (hp : At g p a) {N : ℕ → ℕ}
    (hN : Tendsto (fun i => (g.a i).val * N i) U (𝓝 1)) :
    Tendsto (fun i => (p i:ℝ)/N i) U (𝓝 a) := by
  unfold At at hp
  have ht := (hp.mono_left g.large).div hN one_ne_zero
  rw [div_one] at ht
  exact ht.congr fun i => mul_div_mul_left _ _ (g.a i).property.ne'

def lateral (y : Location) : ℂ := ⟨y 1,y 0⟩

def placeAt (t : ℕ → ℝ) (y : Location) (i : ℕ) :=
  Equator.Plane.place (offset t (lateral y) i)

def sites (g : Grid hν U t) (q : ℕ → ℕ) (y : Location) (i : ℕ) (x : Location) : Site :=
  Outside.turn (q i) (g.cell i (undo x + y)) - placeAt t y i

theorem follows (hq : At g q (y 2)) : g.Follows (sites g q y) := by
  intro x _
  have hu := g.follows_cell (undo x + y) (Set.mem_univ _)
  have hv : Tendsto (fun i => position (g.a i) (placeAt t y i)) atTop
      (𝓝 (![0,y 1,y 0] : Location)) :=
    Axis.MagneticNet.offset_limit g.speed g.scale (lateral y)
  have hh : Tendsto (fun i => position (g.a i) (Outside.turn (q i) (g.cell i (undo x + y))))
      atTop (𝓝 (![x 0,x 1+y 1,x 2+y 0] : Location)) := by
    unfold At at hq
    refine tendsto_pi_nhds.mpr fun k => ?_
    fin_cases k
    · have h := hq.sub (tendsto_pi_nhds.mp hu 2)
      rw [show y 2 - (undo x + y) 2 = x 0 by simp [undo]] at h
      refine h.congr fun i => ?_
      simp [position,Outside.turn_apply,mul_sub]
    · exact tendsto_pi_nhds.mp hu 1
    · exact tendsto_pi_nhds.mp hu 0
  have h := hh.sub hv
  rw [show (![x 0,x 1+y 1,x 2+y 0] : Location) - ![0,y 1,y 0] = x by
    funext k; fin_cases k <;> simp] at h
  exact h.congr fun _ => (position_sub _ _ _).symm

theorem alignment (g : Grid hν U t) (q : ℕ → ℕ) (y : Location) (Z : Table) (i : ℕ) :
    (g.read g.cell (Table.place y Z) i ∘ reindex (Outside.turn (q i))) =
      g.read (sites g q y) (turned Z) i ∘ StatisticalMechanics.shift (placeAt t y i) := by
  funext σ
  simp only [Function.comp_apply,Grid.read,Table.place,turned,sample_push]
  have he : ⇑(Outside.turn (q i)) ∘ (g.cell i ∘ (fun x => x+y)) =
      (fun u => placeAt t y i + u) ∘ (sites g q y i ∘ turn) := by
    funext x
    simp only [Function.comp_apply,sites,undo_turn,add_sub_cancel]
  change sample _ (⇑(Outside.turn (q i)) ∘ (g.cell i ∘ (fun x => x+y))) Z σ = _
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening
end
