module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

/-! Rotation covariance before passing to the limiting stationary
law. Fixed vectors propagate through the moving posterior, and each
of their canonical word increments is invariant on its own box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Finset MeasureTheory Reference
open Meet.Restart
open Meet.Reading (Hilbert event measurable_event project)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {p q : Letters A} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {h : Symmetric β p} {hK : Respects β K} {X Y : Hilbert p}

def Fixed (h : Symmetric β p) (hK : Respects β K) (X : Hilbert p) : Prop :=
  ∀ a : Group3, (h.action hK).operator a⁻¹ X = X

theorem Fixed.add (hx : Fixed h hK X) (hy : Fixed h hK Y) : Fixed h hK (X+Y) := by
  intro a
  rw [map_add,hx a,hy a]

theorem Fixed.layers {k : ℕ} {d D : ℝ} {f : Update.Layers A}
    (h : Symmetric β p) (hK : Respects β K) (hk : 2 ≤ k) (hd : 0 < d)
    (hf : Decays p k d D f) (hi : Update.Invariant β f) : Fixed h hK (summed p f) := by
  intro a
  rw [h.rotate_summed hK a (show 1 ≤ (1:ℕ) from le_rfl) hd (hf.mono hk le_rfl le_rfl)]
  exact congrArg (summed p) (funext fun r => funext fun x => hi r a x)

theorem rotate_inner (h : Symmetric β p) (hK : Respects β K)
    (a : Group3) (r : ℕ) (x : Word A r) (X : Hilbert p) :
    ⟪(Hilbert.tests p).word (box r) x,(h.action hK).operator a⁻¹ X⟫ =
      ⟪(Hilbert.tests p).word (box r) (carryWord β a r x),X⟫ := by
  refine (L2.inner_indicatorConstLp_one (measurable_event _ _) (measure_ne_top _ _) _).trans ?_
  rw [(h.action hK).integral_event,h.pattern hK]
  exact (L2.inner_indicatorConstLp_one (measurable_event _ _) (measure_ne_top _ _) _).symm

theorem Fixed.average (hx : Fixed h hK X) (hp : ∀ S x, 0 < entries p S x)
    (a : Group3) (r : ℕ) (x : Word A r) :
    (Hilbert.sample p hp).average (box r) (carryWord β a r x) X =
      (Hilbert.sample p hp).average (box r) x X := by
  apply mul_left_cancel₀ (hp (box r) x).ne'
  conv_lhs => rw [← h.mass a r x]
  rw [(Hilbert.sample p hp).weighted_average,(Hilbert.sample p hp).weighted_average]
  exact ((rotate_inner h hK a r x X).symm.trans (by rw [hx a]; rfl))

theorem Fixed.canonical (hx : Fixed h hK X) (hp : ∀ S x, 0 < entries p S x) :
    Update.Invariant β (canon hp X) := by
  intro r a x
  simp only [canon,map_sub,hx.average hp]
  cases r with
  | zero => rw [Chain.Scale.Report.Gain.Carrier.inner,map_zero,map_zero]
  | succ r =>
    rw [Chain.Scale.Report.Gain.Carrier.inner,Meet.Reading.Sample.localize_apply]
    simp only [Meet.Reading.Sample.projection]
    simp_rw [(Hilbert.sample p hp).average_expand (Critical.Cut.box_subset (Nat.le_succ r))]
    exact congrArg (_ - ·) (hx.average hp a r
      (project (Critical.Cut.box_subset (Nat.le_succ r)) x))

theorem Fixed.advance [Nonempty A] (hx : Fixed h hK X) (h' : Symmetric β q)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x) (hs : K.push p = q) :
    Fixed h' hK (advance hh hp hs X) := by
  intro a
  rw [advance_apply,h.posterior hK h']
  refine congrArg (Meet.Reading.Reverse.posterior (Hilbert.sample p hp) hs) ?_
  rw [blockSum_apply,map_sum]
  refine Fintype.sum_equiv ((h.action hK).index a⁻¹ m) _ _ fun u => ?_
  rw [(h.action hK).operator_shift,hx a]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
end
