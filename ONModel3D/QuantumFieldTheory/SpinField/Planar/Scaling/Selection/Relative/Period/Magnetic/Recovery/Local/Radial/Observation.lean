module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Coordinates


/-! An atomic observation of a marked chamber. The chain,
observation and input live on the finite coefficient algebra. Only
the real scalar reading is taken on the normal graph space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Network.Flow Module Finset
open scoped Classical

variable {κ J V X ι : Type} [CommRing J] [Algebra ℝ J] [AddCommGroup V] [Module J V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {e : Basis ι ℝ (κ → J)} {a : Mark.Chain κ J V}
    {row : ι → X →L[ℝ] ℝ} {col : ι → X}
    {arm sh : ℕ → X →L[ℝ] X} {L : X →L[ℝ] ℝ} {x : X}


structure Observation (e : Basis ι ℝ (κ → J)) (a : Mark.Chain κ J V)
    (row : ι → X →L[ℝ] ℝ) (col : ι → X) (arm sh : ℕ → X →L[ℝ] X)
    (L : X →L[ℝ] ℝ) (x : X) where
  state : V
  test : V →ₗ[J] J
  scalar : Dual ℝ J
  raw : ∀ n, L (sh n x) = scalar (a.read test state n)
  marked : ∀ n, L (arm n x) = scalar (test (a.marked n state))
  source : ∀ i n, row i (sh (n+1) x) = e.coord i (a.signal state (n+1))
  edge : ∀ i n, L (arm n (col i)) = scalar (a.edge test n (e i))

theorem Observation.renew (h : Observation e a row col arm sh L x) (n : ℕ) :
    L (sh (n+1) x) =
      L (arm n x) + ∑ k ∈ Finset.range n, ∑ i, row i (sh (n-k) x) * L (arm k (col i)) := by
  rw [h.raw,a.observe,map_add,map_sum,h.marked]
  refine congrArg (_ + ·) (sum_congr rfl fun k hk => ?_)
  have he : n-k = n-(k+1)+1 := by have := mem_range.mp hk; omega
  rw [he,coordinates e h.scalar]
  exact sum_congr rfl fun i _ => by rw [h.source,h.edge,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
