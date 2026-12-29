module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Together

/-! Calibration on an accepted finite prefix gives the ideal comparison
for the omitted-center tree at the corresponding terminal radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical Filter MeasureTheory NonGaussian Stress
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine extent)
open Meet.Restart
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}

private theorem radius_iterate (m L n : ℕ) : radius m L n = (combine m)^[n] L := by
  induction n with
  | zero => rfl
  | succ n ih => rw [radius, ih, Function.iterate_succ_apply']

theorem Rule.fixed_match (u : Rule hν hS h hψ freq δ τ g m z t) {l : Filter ℕ}
    (ha : ∀ i : ℕ, ∀ᶠ L in l, Tag.Ready ν (1/2) 2 g m z t ((combine m)^[i] L))
    (k : ℕ) : ∀ᶠ L in l,
    Tag.Match ν (min d (min τ δ)) (Tagged.Omit.row h ψ freq g m z t L k)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) L)) := by
  filter_upwards [(eventually_all_finset (Finset.range (k+1))).mpr fun i _ => ha i] with L hL
  let P (i : ℕ) := i ≤ k
  have hP (i : ℕ) (hi : P i) : accepted ν g m z t L i := by
    rw [accepted, radius_iterate]
    exact hL i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  let K := Mask.update ψ f R e freq g m z t
  let U := Tag.ideal ν ψ f R h.continuous e freq
  have hread (σ : SpinConfiguration 2) (i : ℕ) (hi : i ≤ k+1) :
      (masked hν hS h hψ P freq g m z t L i).read σ = (Tree.push K)^[i] ((U L).read σ) := by
    induction i with
    | zero => simp only [masked, report, Tagged.original hν hS h hψ, Function.iterate_zero_apply, U]
    | succ i ih =>
      have hp : P i := Nat.le_of_succ_le_succ hi
      simp only [masked, report, hp, ↓reduceIte, Tagged.Omit.rule, Function.iterate_succ_apply']
      exact congrArg (Tree.push K) (ih (Nat.le_succ_of_le hp))
  refine Tagged.comparison U _ _ ((Tag.extent_eq m L k).trans (radius_iterate m L (k+1)).symm)
    (fun σ => ?_) (u.calibrated L P hP (k+1)).2
  rw [Tagged.Omit.row, Tree.iterate_read]
  exact (hread σ (k+1) le_rfl).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
