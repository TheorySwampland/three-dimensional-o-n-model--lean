module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Against
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Center

/-! A common centering term for an entire translated family.
The error only depends on the local prefix radius, since the comparison
passes through arbitrarily large receiving boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

variable {X : Type} [Fintype X] {u : Marginals X} {f : ∀ n, Word X n → ℝ}
    {n N a k L₀ : ℕ} {c C d D M : ℝ}

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S y, 0 < entries q S y} {b : X → A}

open Meet.Restart.Layer (translate)
open scoped RealInnerProductSpace

variable {i : Site} {Z : Hilbert q}

theorem Tails.signed (h : Tails u f M d D L₀)
    (hh : Homogeneous q) (hu : Coherent u)
    (hp : ∀ N, Image (u N) (Meet.Taylor.table q hq (box N)) (terminal b))
    (hz : Tendsto (prediction u b hq f) atTop (𝓝 Z))
    (ha : L₀ ≤ a) (hi : i ∈ box n)
    (hw : StatisticalMechanics.move i (box a) ⊆ box n)
    {g : Word A n → ℝ} (hg : ∀ y, |g y| = 1) :
    |(u n).mean (fun x => g (terminal b x) * f a (crop hw x)) -
      ⟪(Hilbert.tests q).expand (box n) g,translate hh i Z⟫| ≤ D * exp (-(d*a)) := by
  have ht := ((translate hh i).continuous.tendsto Z).comp hz
  have hx : Tendsto (fun _ : ℕ => (Hilbert.tests q).expand (box n) g) atTop
      (𝓝 ((Hilbert.tests q).expand (box n) g)) := tendsto_const_nhds
  refine le_of_tendsto ((hx.inner ht).const_sub _).abs ?_
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (n+n)] with N h₁ h₂
  exact h.against hh hu (hp N) ha h₁ hw (move_inside (neg_inside hi) h₂) hg

theorem Tails.centered (h : Tails u f M d D L₀)
    (hh : Homogeneous q) (hu : Coherent u)
    (hp : ∀ N, Image (u N) (Meet.Taylor.table q hq (box N)) (terminal b))
    (hz : Tendsto (prediction u b hq f) atTop (𝓝 Z))
    (ha : L₀ ≤ a) (hi : i ∈ box n)
    (hw : StatisticalMechanics.move i (box a) ⊆ box n)
    {g : Word A n → ℝ} (hg : ∀ y, |g y| = 1) :
    |(u n).mean (fun x => g (terminal b x) * f a (crop hw x)) -
      (Hilbert.sample q hq).law Z * (∑ y, entries q (box n) y * g y) -
      ⟪(Hilbert.tests q).expand (box n) g,translate hh i (fluctuation hq Z)⟫| ≤
      D * exp (-(d*a)) := by
  rw [shifted_constant,sub_sub_sub_cancel_right]
  exact h.signed hh hu hp hz ha hi hw hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
