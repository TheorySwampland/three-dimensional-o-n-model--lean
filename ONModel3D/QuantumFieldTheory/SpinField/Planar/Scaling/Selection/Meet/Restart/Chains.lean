module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise

/-! Compare two chains on the same geometric index. The longer
one starts by applying the block channel once to the finer ideal
sensor. At each later step both sensors then have the same width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open MeasureTheory Filter Critical NonGaussian
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ} (h : Tag.Fits ν ε f R e d)
    (ψ : RealTest) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (n L : ℕ)

def longer :=
  let T := Tag.update ψ f R e freq g m z t
  let P := Tag.ideal ν ψ f R h.continuous e freq L
  (Tree.iterate T (Tree.one P m T).output n).output

def shorter := row h ψ freq g m z t (combine m L) n

theorem longer_read (σ : SpinConfiguration 2) :
    (longer h ψ freq g m z t n L).read σ = (row h ψ freq g m z t L (n+1)).read σ := by
  let T := Tag.update ψ f R e freq g m z t
  let P := Tag.ideal ν ψ f R h.continuous e freq L
  rw [row,Tree.iterate_read,Function.iterate_succ_apply]
  exact Tree.iterate_read T (Tree.one P m T).output σ n

theorem longer_aligned :
    Tag.Aligned (combine (extent m n) (combine m L)) (longer h ψ freq g m z t n L).read := by
  have hi := (Tag.ideal_calibrated ν ψ f R h.continuous e freq L).aligned
  have hs := Tag.Aligned.updated ψ f R e freq g m z t hi 0
  exact Tag.Aligned.updated ψ f R e freq g m z t hs n

theorem shorter_aligned :
    Tag.Aligned (combine (extent m n) (combine m L)) (shorter h ψ freq g m z t n L).read :=
  Tag.Aligned.updated ψ f R e freq g m z t
    (Tag.ideal_calibrated ν ψ f R h.continuous e freq (combine m L)).aligned n

def gap :=
  ∫ σ, ((longer h ψ freq g m z t n L).distance (shorter h ψ freq g m z t n L) 0 σ)^2
    ∂ν.toMeasure

def idealLoss :=
  ∫ σ, (Noise.idealGap ψ f R e freq g m z t
    (longer h ψ freq g m z t n L) (shorter h ψ freq g m z t n L) 0 σ)^2 ∂ν.toMeasure

theorem successor_distance {X : Type} [Fintype X] {M N : ℕ}
    (T : Site → Word X M → Law X) (P Q : Sensor X 0 N) (j : ℕ)
    (σ : SpinConfiguration 2) (i : Site) :
    (Tree.iterate T P (j+1)).output.distance (Tree.iterate T Q (j+1)).output i σ =
      (Tree.one (Tree.iterate T P j).output M T).output.distance
        (Tree.one (Tree.iterate T Q j).output M T).output i σ := by
  have he (R : Sensor X 0 N) :
      (Tree.iterate T R (j+1)).output.read σ =
        (Tree.one (Tree.iterate T R j).output M T).output.read σ := by
    rw [Tree.iterate_read,Function.iterate_succ_apply']
    change _ = Tree.push T ((Tree.iterate T R j).output.read σ)
    rw [Tree.iterate_read]
  simp only [Sensor.distance,he]

theorem next :
    gap h ψ freq g m z t (n+1) L =
      let T := Tag.update ψ f R e freq g m z t
      let P := longer h ψ freq g m z t n L
      let Q := shorter h ψ freq g m z t n L
      ∫ σ, ((Tree.one P m T).output.distance (Tree.one Q m T).output 0 σ)^2 ∂ν.toMeasure := by
  let T := Tag.update ψ f R e freq g m z t
  let P := (Tree.one (Tag.ideal ν ψ f R h.continuous e freq L) m T).output
  let Q := Tag.ideal ν ψ f R h.continuous e freq (combine m L)
  exact integral_congr_ae (.of_forall fun σ => congrArg (fun u : ℝ => u^2)
    (successor_distance T P Q n σ 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
