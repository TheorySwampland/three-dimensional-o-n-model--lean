module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Density.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Rough.Comparison

/-! Compare the full square of a monomial error to a sum of positive
envelope moments. The same comparison covers every exterior free law and
the full law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density.Cover

open Critical MeasureTheory NonGaussian QFTInfra.Foundation
open Stress.Multiple.Expansion.Window (Block)
open Stress.Fixed.Gap.Report (Outside)
open Point.Trim (sample sample_continuous)
open Recovery.Strong.Mesh (field)

local notation "Ω" => SpinConfiguration 2

variable {ν q : ProbabilityMeasure Ω} {S : LatticeFamily} {a : Spacing} {r : ℕ} {R : ℝ}
    {k : ℕ} (P : Cover k) {b : Block}

def retained (b : Block) (φ : Field 2) : ℝ :=
  ∑ v ∈ P.kept b.n, (P.term b v).value φ

private theorem value_pair (b : Block) (u v : P.Label b.n) (φ : Field 2) :
    (P.term (b.join b) (Fin.append u v)).value φ =
      (P.term b u).value φ * (P.term b v).value φ := by
  refine (Fin.prod_univ_add (a := b.n) (b := b.n)
    (fun j => φ ((P.term (b.join b) (Fin.append u v)).tests j))).trans ?_
  simp only [Block.value,Block.tests,term,Block.join,resolve,Fin.append_left,Fin.append_right]
  rfl

theorem square_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hq : Outside q r ∨ q = ν) (z : Spacing → Spacing) (ha : 16 * (a.val * (r : ℝ)) < R)
    (hb : b.compact) (hp : P.Fills b)
    (hout : ∀ j y, y ∈ tsupport ⇑(b.f j) → R < radius y)
    {g : Fin (b.n+b.n) → RealTest} (hg : ∀ j, HasCompactSupport ⇑(g j))
    (hdom : ∀ j y, |(b.join b).f j y| ≤ g j y) :
    (∫ σ, (sample S z a b σ - P.retained b (field S z a σ)) ^ 2 ∂q.toMeasure) ≤
      P.mass (law ν S z a) g := by
  let d := b.join b
  have hd : d.compact := Block.compact_join hb hb
  have hdo (j : Fin d.n) (y : Point 2) (hy : y ∈ tsupport ⇑(d.f j)) : R < radius y := by
    change Fin (b.n + b.n) at j
    refine Fin.addCases (fun i h => ?_) (fun i h => ?_) j hy
    · exact hout i y (by simpa only [d,Block.join,Fin.append_left] using h)
    · exact hout i y (by simpa only [d,Block.join,Fin.append_right] using h)
  let A (u v : P.Label b.n) := sample S z a (P.term d (Fin.append u v))
  have hi (u v) : Integrable (A u v) q.toMeasure :=
    (sample_continuous hS a (P.term_compact hd (Fin.append u v))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (σ : Ω) : (sample S z a b σ - P.retained b (field S z a σ)) ^ 2 =
      ∑ u ∈ P.lost b.n, ∑ v ∈ P.lost b.n, A u v σ := by
    rw [sample,retained,P.value_remainder hb hp,pow_two,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      (P.value_pair b u v _).symm
  simp_rw [he]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => hi u v)]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [integral_finsetSum _ (fun v _ => hi u v)]
  refine Finset.sum_le_sum fun v _ => ?_
  let w : P.Label d.n := Fin.append u v
  exact Cap.comparison hν hS hq z ha (P.term d w) (P.term_compact hd w)
    (fun j y hy => hdo j y (P.term_support hd w j hy)) (P.resolve_compact w hg)
    (fun j => P.piece_le (w j) (hd j) (hg j) (hdom j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density.Cover
end
