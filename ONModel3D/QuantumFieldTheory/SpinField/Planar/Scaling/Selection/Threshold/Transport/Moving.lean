module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Source

/-! A comparison on moving lattice sites at a single realization per
law determines the Gram forms of a finite-dimensional spectral window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Collision (State)
open Stress (position)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {p : RealTest} {X I : Type*}
    {Q : X → ↥(clusterLaws ν S p)} {g : X → ℝ}

namespace SiteRow

abbrev Sites (d : SiteRow) := ∀ i, Fin (d.word i).n → Site

def read (d : SiteRow) (ν : State) (S : LatticeFamily) (p : RealTest)
    (a : Spacing) (u : d.Sites) : ℝ :=
  ∑ i, d.weight i * ((probeUnit ν S p a).val ^ (d.word i).n *
    spinMoment ν (d.word i).l (u i))

def Approaches (d : SiteRow) (a : ℕ → Spacing) (u : ℕ → d.Sites) : Prop :=
  ∀ i, Tendsto (fun j => position (a j) ∘ u j i) atTop (𝓝 (d.word i).y)

theorem Approaches.limit {d : SiteRow} {a : ℕ → Spacing} {u : ℕ → d.Sites}
    (h : d.Approaches a u) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {μ : FieldLaw 2} (ha : Vanishing a)
    (ht : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ)) :
    Tendsto (fun j => d.read ν S p (a j) (u j)) atTop (𝓝 (d.eval μ)) :=
  tendsto_finsetSum _ fun i _ => (Equator.Magnetic.tendsto hν hS hp ha ht
    (d.word i).l (d.word i).separated (x := fun j => u j i) (h i)).const_mul _

end SiteRow

/-- At any prescribed accuracy the continuum positions and coefficients
are fixed in advance. The lattice representatives may depend on the law. -/
def Moving (Q : X → ↥(clusterLaws ν S p)) (g : X → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ d : SiteRow, ∀ x : X, ∃ (a : ℕ → Spacing) (u : ℕ → d.Sites),
    Vanishing a ∧ Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 (Q x).val) ∧
    d.Approaches a u ∧ ∃ᶠ j in atTop, dist (d.read ν S p (a j) (u j)) (g x) ≤ ε

theorem Moving.sampled (h : Moving Q g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) : Sampled Q g := by
  intro ε he
  obtain ⟨d,hd⟩ := h _ (half_pos he)
  refine ⟨d,fun x => ?_⟩
  obtain ⟨a,u,ha,ht,hu,hg⟩ := hd x
  have hx : dist (d.eval (Q x).val) (g x) ≤ ε / 2 :=
    le_of_tendsto_of_frequently ((hu.limit hν hS hp ha ht).dist tendsto_const_nhds) hg
  refine ⟨a,ha,ht,Eventually.frequently ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (d.sync hν hS hp (Q x) a ha ht) _ (half_pos he)]
    with j hj
  exact (dist_triangle _ (d.eval (Q x).val) _).trans ((add_le_add hj.le hx).trans_eq (add_halves _))

theorem Moving.measured (h : Moving Q g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) : Measured Q g :=
  (h.sampled hν hS hp).measured hν hS hp

variable {F : X → Fiber} {u : ∀ x, I → (F x).E}

theorem table_of_sites [TopologicalSpace X] (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Continuous Q)
    (ht : ∀ x, Cut.Heat (F x).heat)
    (hm : ∀ (n : ℕ) i j, Moving Q (fun x => ⟪((F x).heat ^ n) (u x i),u x j⟫_ℝ))
    (hmag : ∀ x i, u x i ∈ (F x).magnetic)
    (hi : ∀ x (n : ℕ) i, ((F x).heat ^ n) (u x i) ∈ (F x).invariant)
    (hd : ∀ x, ∀ e ∈ (F x).cubic, (∀ i, ⟪u x i,e⟫_ℝ = 0) → e = 0) :
    ∃ w : ∀ x, ℕ × I → (F x).E,
      Cut.Table (fun x => (F x).heat) (Real.exp (-3))
        (fun x => (F x).magnetic ⊓ (F x).invariant) w := by
  have h : Source Q F u :=
    ⟨fun n i j => (hm n i j).measured hν hS hp,ht,hmag,hi,hd⟩
  exact h.table hν hS hp hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
