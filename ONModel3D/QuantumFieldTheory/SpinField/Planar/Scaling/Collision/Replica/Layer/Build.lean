module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Link

/-! Normalized estimates for every subfamily, with the vacuum of each
layer divided out separately. The error is quadratic in the cost of
the single layer that is being replaced. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose Legs)

variable {K : Type} [Fintype K] {ν : State} {f : K → Dose} {a b : Site → ℝ}
    {u : K → ℝ} {U : ℝ} {P N : Legs} {d : ℕ}

theorem Interior.family (h : Interior ν f a b u) (hν : IsFreeBoundaryState betaChi ν)
    (hu : ∑ j, u j ≤ U) :
    Family ν f (extend ν (Layer.total f Finset.univ) a b U)
      (extend ν (Layer.total f Finset.univ) b a U) u (Link ν f a b) := by
  have hU := (Finset.sum_nonneg fun j _ => h.nonneg j).trans hu
  exact ⟨h.pos,h.scale hν hu,h.separated hν hU,h.cost hν hU,h.disjoint,h.apart_link⟩

theorem Interior.read_le (h : Interior ν |f| a b u) (hν : IsFreeBoundaryState betaChi ν)
    (hf : Signed f) (hU : ∑ i, u i ≤ U) (he : Visible ν (Layer.total |f| Finset.univ) a b P N)
    (hp : P.length ≤ d) (s : Finset K) :
    |read ν f s P N| ≤ Real.exp (4 * U ^ 2) * (d.factorial : ℝ) *
      (growth U ^ (P.length + N.length) * Probe.load a b P N) := by
  have hr := (h.family hν hU).read_le hν hf hU (h.allowed he) hp s
  rwa [he.load] at hr

theorem Interior.step [DecidableEq K] (h : Interior ν |f| a b u)
    (hν : IsFreeBoundaryState betaChi ν) (hf : Signed f) (hU : ∑ i, u i ≤ U)
    (he : Visible ν (Layer.total |f| Finset.univ) a b P N)
    (hp : P.length ≤ d) (hn : N.length ≤ d) {s : Finset K} {j : K} (hj : j ∉ s) :
    |read ν f (insert j s) P N - advance ν f s j P N| ≤
      charge d U * (u j)^2 * (growth U ^ (P.length + N.length) * Probe.load a b P N) := by
  have hr := (h.family hν hU).step hν hf hU (h.allowed he) hp hn hj
  rwa [he.load] at hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
