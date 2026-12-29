module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Geometric
import Mathlib.Tactic.Linarith
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Align adjacent masked chains at their exact terminal width.
Both conditional laws are evaluated on the same spin sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology
local notation "MaskUpdate" => Recovery.Letter.Restart.Mask.update

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ} (h : Tag.Fits ν ε f R e d)
    (ψ : RealTest) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)

def row (L n : ℕ) :=
  (Tree.iterate (MaskUpdate ψ f R e freq g m z t)
    (Tag.ideal ν ψ f R h.continuous e freq L) n).output

variable (n L : ℕ)

def longer :=
  let K := MaskUpdate ψ f R e freq g m z t
  let P := Tag.ideal ν ψ f R h.continuous e freq L
  (Tree.iterate K (Tree.one P m K).output n).output

def shorter := row h ψ freq g m z t (combine m L) n

theorem longer_read (σ : SpinConfiguration 2) :
    (longer h ψ freq g m z t n L).read σ = (row h ψ freq g m z t L (n+1)).read σ := by
  let K := MaskUpdate ψ f R e freq g m z t
  let P := Tag.ideal ν ψ f R h.continuous e freq L
  rw [row,Tree.iterate_read,Function.iterate_succ_apply]
  exact Tree.iterate_read K (Tree.one P m K).output σ n

theorem aligned :
    Tag.Aligned (combine (extent m n) (combine m L)) (longer h ψ freq g m z t n L).read ∧
    Tag.Aligned (combine (extent m n) (combine m L)) (shorter h ψ freq g m z t n L).read := by
  have hi (j) := (Tag.ideal_calibrated ν ψ f R h.continuous e freq j).aligned
  exact ⟨Recovery.Letter.Restart.Mask.updated ψ f R e freq g m z t
    (Recovery.Letter.Restart.Mask.updated ψ f R e freq g m z t (hi L) 0) n,
    Recovery.Letter.Restart.Mask.updated ψ f R e freq g m z t (hi (combine m L)) n⟩

def gap :=
  ∫ σ, ((longer h ψ freq g m z t n L).distance (shorter h ψ freq g m z t n L) 0 σ)^2
    ∂ν.toMeasure

theorem gap_all (hν : IsFreeBoundaryState betaChi ν) (i : Site) :
    (∫ σ, ((longer h ψ freq g m z t n L).distance
      (shorter h ψ freq g m z t n L) i σ)^2 ∂ν.toMeasure) = gap h ψ freq g m z t n L := by
  let K := MaskUpdate ψ f R e freq g m z t
  have hK (i : Site) : K i = K 0 := rfl
  have hi (N : ℕ) := Recovery.Letter.Restart.ideal ν ψ f R h.continuous e freq N
  have hs := (hi (combine m L)).iterate hK n
  exact (((hi L).iterate hK 0).iterate hK n).square hs (Threshold.state_of_free hν).stationary i

theorem mean_gap (hν : IsFreeBoundaryState betaChi ν) (i : Site) :
    (∫ σ, distance (row h ψ freq g m z t L (n+1))
      (row h ψ freq g m z t (combine m L) n) i σ ∂ν.toMeasure)^2 ≤ gap h ψ freq g m z t n L := by
  let P := longer h ψ freq g m z t n L
  let Q := shorter h ψ freq g m z t n L
  have hx : MemLp (P.distance Q i) 2 ν.toMeasure :=
    MemLp.of_bound (P.distance_test Q i).1.aestronglyMeasurable 2
      (.of_forall fun σ => (Real.norm_eq_abs _).le.trans ((P.distance_test Q i).2 σ))
  have he := (StatisticalMechanics.Stiffness.Stem.sq_integral_le hx).trans_eq
    (gap_all h ψ freq g m z t n L hν i)
  simpa only [P,Q,shorter,Sensor.distance,longer_read,distance] using he

theorem next :
    gap h ψ freq g m z t (n+1) L =
      let K := MaskUpdate ψ f R e freq g m z t
      let P := longer h ψ freq g m z t n L
      let Q := shorter h ψ freq g m z t n L
      ∫ σ, ((Tree.one P m K).output.distance (Tree.one Q m K).output 0 σ)^2 ∂ν.toMeasure := by
  let K := MaskUpdate ψ f R e freq g m z t
  let P := (Tree.one (Tag.ideal ν ψ f R h.continuous e freq L) m K).output
  let Q := Tag.ideal ν ψ f R h.continuous e freq (combine m L)
  exact integral_congr_ae (.of_forall fun σ => congrArg (fun u : ℝ => u^2)
    (successor_distance K P Q n σ 0))

def Adjacent (F : Filter ℕ) : Prop :=
  ∀ n i, ∀ η : ℝ, 0 < η → ∀ᶠ L in F,
    (∫ σ, distance (row h ψ freq g m z t L (n+1))
      (row h ψ freq g m z t (combine m L) n) i σ ∂ν.toMeasure) ≤ allowance n + η

theorem of_step {F : Filter ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ n, ∀ η : ℝ, 0 < η → ∀ᶠ L in F,
      gap h ψ freq g m z t (n+1) L ≤ gap h ψ freq g m z t n L/4 + η) :
    Adjacent h ψ freq g m z t F := by
  have he (n : ℕ) : ∀ η : ℝ, 0 < η → ∀ᶠ L in F,
      gap h ψ freq g m z t n L ≤ allowance n ^ 2 + η := by
    induction n with
    | zero =>
      intro η hη
      refine Eventually.of_forall fun L => ?_
      let P := longer h ψ freq g m z t 0 L
      let Q := shorter h ψ freq g m z t 0 L
      have hb := ((P.distance_test Q 0).mul (P.distance_test Q 0)).mean ν.toMeasure
      have hu : gap h ψ freq g m z t 0 L ≤ 4 :=
        (le_abs_self _).trans (by simpa only [gap,sq,show (2:ℝ)*2 = 4 by norm_num] using hb)
      exact hu.trans (by rw [allowance,pow_zero]; linarith)
    | succ n ih =>
      intro η hη
      filter_upwards [hs n (η/2) (half_pos hη),ih η hη] with L hL hL'
      rw [allowance_next]
      linarith only [hL,hL',hη]
  intro n i η hη
  have hn : 0 ≤ allowance n := by unfold allowance; positivity
  filter_upwards [he n (η^2) (by positivity)] with L hL
  exact le_of_sq_le_sq ((mean_gap h ψ freq g m z t n L hν i).trans
    (hL.trans (by nlinarith))) (by positivity)

variable {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2} {c : Spacing}

theorem matched (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hψ : Stair.Interior ψ)
    (hm : ∀ n : ℕ, ∀ᶠ L in joint hν S p μ c,
      Tag.Match ν d (row h ψ freq g m z t L n)
        (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L))) :
    Matched hν hS p μ c (K := channel ψ f R e freq g m z t) interior (tight h freq hψ) d := by
  intro j _
  refine Eventually.of_forall fun n => ?_
  filter_upwards [hm n] with L hL
  dsimp only
  rw [rule,original hν hS h hψ,original hν hS h hψ]
  exact hL.localAll _

variable [MeasurableSingletonClass A]

theorem limit {F : Filter ℕ} [F.NeBot] (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hψ : Stair.Interior ψ)
    (hv : Tendsto (fun L => law ν S (boxUnit hν) (mesh L)) F (𝓝 μ))
    (hv' : Tendsto (fun L => law ν S (boxUnit hν) (mesh (combine m L))) F (𝓝 μ))
    (ha : Adjacent h ψ freq g m z t F) :
    let K := channel ψ f R e freq g m z t
    ∃ T : Table (A × Tag.Bits), ∀ V x,
      Tendsto (fun n => entries (K.push^[n] ((reader h ψ freq).sensor.draw μ)) V x)
        atTop (𝓝 (T V x)) := by
  intro K
  refine Samples.converge (K := K) interior
    (samples h hν hS hψ (L := id) hv) (samples h hν hS hψ (L := combine m) hv')
    summable_allowance ?_
  simp only [K,rule]
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
