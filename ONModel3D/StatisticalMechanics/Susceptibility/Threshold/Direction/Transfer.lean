module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Wall
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Result

/-! Directional transfer from a single sequence of signed lattice
insertions. The same wall predictions work for the two pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter PhaseDiagram Synchronous
open Determinant (Frame Limits)
open scoped Topology

/-- `u,w` are the magnetic centres, `v` the signed displacement from `u`,
`r` its limiting length and `a` the normalization of the insertion. -/
structure Shift where
  u : ℕ → Point
  w : ℕ → Point
  v : ℕ → ℕ → Point
  r : ℕ → ℝ
  a : ℕ → ℕ → ℝ
  A : ℕ → ℝ
  c : ℝ

structure Shift.Approaches (T : Shift) (x z e : Point) : Prop where
  first : Tendsto T.u atTop (𝓝 x)
  second : Tendsto T.w atTop (𝓝 z)
  offset : ∀ᶠ j in atTop, Tendsto (T.v j) atTop (𝓝 (T.r j • e))
  pos : ∀ j, 0 < T.r j
  radius : Tendsto T.r atTop (𝓝 0)
  ratio : ∀ᶠ j in atTop, 0 < T.A j ∧ Tendsto (T.a j) atTop (𝓝 (T.A j))
  coeff : 0 < T.c

/-- Replacement by each coordinate's local predictions in the separated boxes. -/
structure Wall.Tests (P : Wall) (D : ℕ → Frame) (T : Shift) (L : ℕ → Reading →ₗ[ℝ] ℝ) :
    Prop where
  bound : P.Bound L
  replace : ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, ∀ k, L q.2 (P.X q k * P.Z q k) =
    L q.2 (innerVector (D q.2) (T.u q.2) (T.v q.1 q.2) (T.r q.1) (T.a q.1 q.2) T.c k *
      magnetic (D q.2) (T.w q.2) k)

def Predicted (β : ℝ) (D : ℕ → Frame) (x z e : Point) : Prop :=
  ∃ (T : Shift) (P : Wall), T.Approaches x z e ∧ P.Small ∧
    P.Tests D T (fun _ => E (XY.freeState β)) ∧ P.Tests D T (fun i => functional (D i) β)

variable {D : ℕ → Frame} {β : ℝ} {x z e : Point} {m l : Pair} {f h : Triple}

theorem Wall.Tests.paired {P : Wall} {T : Shift} {L : ℕ → Reading →ₗ[ℝ] ℝ}
    (hw : P.Tests D T L) (hp : P.Small) (ht : T.Approaches x z e)
    (hxz : x ≠ z) (he : e ≠ 0)
    (hm : PairLimit (fun i a b => L i ((D i).W a b)) m)
    (hf : TripleLimit (fun i y a b => L i ((D i).X y * (D i).W a b)) f) :
    Paired m f x z e T.r T.a T.c := by
  refine Paired.of_residual hm hf hxz he ht.pos ht.radius ht.first ht.second ht.offset
    ((hp.zero hw.bound).congr' ?_)
  filter_upwards [hw.replace] with q hq
  exact (Finset.sum_congr rfl fun k _ => hq k).trans (read_innerVector ..)

/-- The joint kernel limits, the small-pair estimate and the two wall tests
give every input to the off-diagonal quotient argument. -/
theorem Transfer.of_predictions (hl : Limits β D m l f h)
    (hpos : ∀ x z, x ≠ z → 0 < m x z)
    (hdm : ∀ x z, x ≠ z → DifferentiableAt ℝ (fun u => m u z) x)
    (hdl : ∀ x z, x ≠ z → DifferentiableAt ℝ (fun u => l u z) x)
    (hs : ∀ z, Tendsto (fun x => l x z / m x z) (𝓝[≠] z) (𝓝 0))
    (hp : ∀ x z, x ≠ z → ∀ d, Predicted β D x z (axis d)) :
    Transfer m l f h := by
  refine ⟨hpos,hdm,hdl,hs,fun x z hxz d => ?_⟩
  obtain ⟨T,P,ht,hP,h₁,h₂⟩ := hp x z hxz d
  have he : axis d ≠ 0 := by
    simpa only [axis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero d
  exact Slopes.of_pairings (hdm _ _ hxz) (hdl _ _ hxz) ht.pos ht.radius ht.ratio ht.coeff
    (h₁.paired hP ht hxz he hl.ordinary hl.inserted)
    (h₂.paired hP ht hxz he hl.remote hl.mixed)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
