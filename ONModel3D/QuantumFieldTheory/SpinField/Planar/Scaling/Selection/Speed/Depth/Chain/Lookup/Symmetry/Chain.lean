module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Geometric
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Align the two restarts at their common terminal width. The same
lookup acts at every site, so their squared distance is stationary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Meet.Restart
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ} (h : Tag.Fits ν ε f R e d)
    (ψ : RealTest) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z : ℝ)
    (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits))

def row (L n : ℕ) :=
  (Tree.iterate (Lookup.update ψ f g m z D)
    (Tag.ideal ν ψ f R h.continuous e freq L) n).output

variable (n L : ℕ)

def longer :=
  let K := Lookup.update ψ f g m z D
  let P := Tag.ideal ν ψ f R h.continuous e freq L
  (Tree.iterate K (Tree.one P m K).output n).output

def shorter := row h ψ freq g m z D (combine m L) n

theorem longer_read (σ : SpinConfiguration 2) :
    (longer h ψ freq g m z D n L).read σ = (row h ψ freq g m z D L (n+1)).read σ := by
  let K := Lookup.update ψ f g m z D
  let P := Tag.ideal ν ψ f R h.continuous e freq L
  rw [row,Tree.iterate_read,Function.iterate_succ_apply]
  exact Tree.iterate_read K (Tree.one P m K).output σ n

theorem aligned (hb : Balanced D) :
    Tag.Aligned (combine (extent m n) (combine m L)) (longer h ψ freq g m z D n L).read ∧
    Tag.Aligned (combine (extent m n) (combine m L)) (shorter h ψ freq g m z D n L).read := by
  have hi (j) := (Tag.ideal_calibrated ν ψ f R h.continuous e freq j).aligned
  let P := Tag.ideal ν ψ f R h.continuous e freq L
  have ha := Lookup.aligned ψ f g m z hb (P := P) (hi L) 0
  exact ⟨Lookup.aligned ψ f g m z hb
    (P := (Tree.one P m (Lookup.update ψ f g m z D)).output) ha n,
    Lookup.aligned ψ f g m z hb (hi (combine m L)) n⟩

def gap :=
  ∫ σ, ((longer h ψ freq g m z D n L).distance (shorter h ψ freq g m z D n L) 0 σ)^2
    ∂ν.toMeasure

theorem gap_all (hν : IsFreeBoundaryState betaChi ν) (i : Site) :
    (∫ σ, ((longer h ψ freq g m z D n L).distance
      (shorter h ψ freq g m z D n L) i σ)^2 ∂ν.toMeasure) = gap h ψ freq g m z D n L := by
  let K := Lookup.update ψ f g m z D
  have hK (i : Site) : K i = K 0 := rfl
  have hi (N : ℕ) := Recovery.Letter.Restart.ideal ν ψ f R h.continuous e freq N
  have hs := (hi (combine m L)).iterate hK n
  exact (((hi L).iterate hK 0).iterate hK n).square hs (Threshold.state_of_free hν).stationary i

theorem mean_gap (hν : IsFreeBoundaryState betaChi ν) (i : Site) :
    (∫ σ, distance (row h ψ freq g m z D L (n+1))
      (row h ψ freq g m z D (combine m L) n) i σ ∂ν.toMeasure)^2 ≤ gap h ψ freq g m z D n L := by
  let P := longer h ψ freq g m z D n L
  let Q := shorter h ψ freq g m z D n L
  have hx : MemLp (P.distance Q i) 2 ν.toMeasure :=
    MemLp.of_bound (P.distance_test Q i).1.aestronglyMeasurable 2
      (.of_forall fun σ => (Real.norm_eq_abs _).le.trans ((P.distance_test Q i).2 σ))
  have he := (StatisticalMechanics.Stiffness.Stem.sq_integral_le hx).trans_eq
    (gap_all h ψ freq g m z D n L hν i)
  simpa only [P,Q,shorter,Sensor.distance,longer_read,distance] using he

theorem next :
    gap h ψ freq g m z D (n+1) L =
      let K := Lookup.update ψ f g m z D
      let P := longer h ψ freq g m z D n L
      let Q := shorter h ψ freq g m z D n L
      ∫ σ, ((Tree.one P m K).output.distance (Tree.one Q m K).output 0 σ)^2 ∂ν.toMeasure := by
  let K := Lookup.update ψ f g m z D
  let P := (Tree.one (Tag.ideal ν ψ f R h.continuous e freq L) m K).output
  let Q := Tag.ideal ν ψ f R h.continuous e freq (combine m L)
  exact integral_congr_ae (.of_forall fun σ => congrArg (fun u : ℝ => u^2)
    (Tagged.successor_distance K P Q n σ 0))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
end
