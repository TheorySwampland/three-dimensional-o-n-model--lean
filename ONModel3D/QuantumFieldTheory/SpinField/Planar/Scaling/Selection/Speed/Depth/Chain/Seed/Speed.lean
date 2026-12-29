module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Curve

/-! A derivative bound for the probe-normalized windows gives a
bound on the actual adjacent detector displacement. The comparison
uses one depth at both endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}


open Asymptotics Reference
open Thermal.Exclusion.Wall.Prediction (pin)
open Meet.Weight (actual)
variable [MeasurableSingletonClass A] {l : Filter ℕ} {w D : ℕ → ℝ}
    {p : RealTest} {c : Spacing}
    (u : Rule hν hS h hψ freq δ τ g m z t)
    (hδ : 0 < δ) (hτ : τ ≤ δ/2)
    (hw : Meet.PositiveScale l w) (hc : Common l w D)
    (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    (hs : Tendsto (ratio hν S p c ∘ radius m L) l (𝓝 1))
include u hδ hτ hw hc ha hs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem perturbation (T : Detector (A × Tag.Bits) X) (s : ℕ) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let Y := initial ν S (scale ν S p c) (Tagged.reader h ψ freq) m L
    let Z := letters hν S h ψ freq g m z t L
    (fun n => (T.read (Z (n+1)) - T.read (Z n)) -
      (T.read (fresh K Y (actual w D n) (n+1)) - T.read (fresh K Y (actual w D n) n)))
      =O[l] fun n => w n^s := by
  intro K Y Z
  have hread (j : ℕ) :
      (fun n => T.read (Z (n+j)) - T.read (fresh K Y (actual w D n) (n+j))) =O[l]
        fun n => w n^s :=
    detector_bigO T fun N v => accuracy u hδ hτ hw hc ha hs j N v s
  refine ((hread 1).sub (hread 0)).congr_left fun n => ?_
  simp only [Nat.add_zero]
  abel

theorem speed (hm : 0 < m) (T : Detector (A × Tag.Bits) X)
    (hd : let K := Tagged.Omit.channel ψ f R e freq g m z t
      let U := Tagged.reader h ψ freq
      let t₀ := Speed.time (Real.log (width L)) (Real.log (width m))
      ∃ C ≥ (0:ℝ), ∀ᶠ n in l, ∀ x ∈ Set.Icc (t₀ n) (t₀ (n+1)),
        ∃ v, HasDerivAt (fun s => T.read (curve ν S p c U K (actual w D n) s)) v x ∧
          ‖v‖ ≤ C * w n) :
    let Z := letters hν S h ψ freq g m z t L
    (fun n => T.read (Z (n+1)) - T.read (Z n)) =O[l] w := by
  intro Z
  have hk : ∀ᶠ n in l, actual w D n ≤ n :=
    (segment hw hc ha 0).mono fun _ h => h.1
  have hb := increment_bound hS p c (Tagged.reader h ψ freq)
    (Tagged.Omit.channel ψ f R e freq g m z t) T L hm hk hd
  have he := perturbation u hδ hτ hw hc ha hs T 1
  simp only [pow_one] at he
  exact (he.add hb).congr_left fun n => sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
