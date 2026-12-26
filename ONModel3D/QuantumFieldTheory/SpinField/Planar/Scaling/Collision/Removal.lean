module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Lattice

/-! Each fixed list of magnetic windows passes to the common field
limit. The positional sum is finite before the mesh is sent to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {p n : List RealTest} {a : RealTest}

private theorem Input.tendsto_real_part (h : Input ν S z μ Δ) (p n : List RealTest) :
    Tendsto (fun d => (moment (law ν S z d) p n).re) atBot (𝓝 (moment μ p n).re) :=
  (Complex.continuous_re.tendsto _).comp (tendsto_moment h.limit p n)

theorem Input.moment_real (h : Input ν S z μ Δ) (hp : Windows p) (hn : Windows n) :
    moment μ p n = ((moment μ p n).re : ℂ) :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_moment h.limit p n)
    ((Complex.continuous_ofReal.tendsto _).comp (h.tendsto_real_part p n))
    (Eventually.of_forall fun d => law_moment_real h.free h.raw z d hp hn)

theorem Input.moment_nonneg (h : Input ν S z μ Δ) (hp : Windows p) (hn : Windows n) :
    0 ≤ (moment μ p n).re :=
  ge_of_tendsto (h.tendsto_real_part p n)
    (Eventually.of_forall fun d => law_moment_nonneg h.free h.raw z d hp hn)

theorem Input.moment_unbalanced (h : Input ν S z μ Δ) (hp : Windows p) (hn : Windows n)
    (hne : p.length ≠ n.length) : moment μ p n = 0 :=
  tendsto_nhds_unique (tendsto_moment h.limit p n) (tendsto_const_nhds.congr fun d =>
    (law_moment_unbalanced h.free h.raw z d hp hn hne).symm)

/-- A charge pairs with any opposite insertion, including each occurrence
of a repeated window. The other labels stay in their original order. -/
theorem Input.moment_remove (h : Input ν S z μ Δ) (ha : Window a) (hp : Windows p)
    (hn : Windows n) :
    (moment μ (a :: p) n).re ≤ ∑ j : Fin n.length,
      (moment μ [a] [n.get j]).re * (moment μ p (n.eraseIdx j.val)).re :=
  le_of_tendsto_of_tendsto (h.tendsto_real_part (a :: p) n)
    (tendsto_finsetSum _ fun j _ => (h.tendsto_real_part [a] [n.get j]).mul
      (h.tendsto_real_part p (n.eraseIdx j.val)))
    (Eventually.of_forall fun d => law_moment_remove h.free h.raw z d ha hp hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
