module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Copy

/-! Identify the shorter trial by the independent initial words at the
restart cut, then restore the entire private sample above that cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

variable {R : Layout m} {k : ℕ} {r : Rows L B} {v : Rows R B}
    {t : Balance.Track B ρ J b G}

local instance (priority := 2000) indexDecidableProjection (L : Layout m) : DecidableEq L.Index :=
  fun x y => Classical.propDecidable (x = y)

namespace Extends

variable (h : Extends L R k) (t : Balance.Track B ρ J b G)

def pad (y : ↥L.leaf → Word B m) : L.State B U
  | .inl p => y p.1 p.2
  | .inr _ => Classical.ofNonempty

def Agrees (L : Layout m) (k : ℕ) (H : Word B m → Law B)
    (r : Rows L B) (v : Rows R B) (η : Pattern 2 L.region) (ξ : Pattern 2 R.region) :=
  ∀ (z : ↥L.leaf) d, v.output H ξ k (R.down k z.val d) = r.sensor z d η

include h in
theorem words (hl : R.Separate)
    {η : Pattern 2 L.region} {ξ : Pattern 2 R.region}
    (hc : Agrees L k ρ.kernel r v η ξ) :
    Independent ((v.book t).law ξ) (fun w (z : ↥L.leaf) => R.word b k w z.val)
      (fun z => Law.array (fun d => r.sensor z d η)) := by
  let z (q : ↥L.leaf × ↥(box m)) := R.down k q.1.val q.2
  have hs (y : ↥L.leaf) : (k+1,y.val) ∈ R.nodes :=
    h.node 0 y.val ((L.base _).mpr y.property)
  have hz : Function.Injective z := by
    intro x y he
    obtain ⟨hu,hv⟩ := hl k _ _ (hs x.1) (hs y.1) x.2 y.2 he
    exact Prod.ext (Subtype.ext hu) hv
  have hv := v.independent t ξ hl hz (fun q => R.closed k _ (hs q.1) q.2)
  unfold Agrees at hc
  simp only [z,hc] at hv
  exact Independent.group (K := fun z d => r.sensor z d η)
    (x := fun w (z : ↥L.leaf) => R.word b k w z.val) hv

include h in
theorem first (hl : R.Separate)
    {η : Pattern 2 L.region} {ξ : Pattern 2 R.region}
    (hc : Agrees L k ρ.kernel r v η ξ)
    (f : L.State B U → ℝ) (hf : ∀ x y, Growth.Earlier (r.book t) 1 x y → f x = f y) :
    ((v.book t).law ξ).mean (f ∘ h.project b) = ((r.book t).law η).mean f := by
  let g : (↥L.leaf → Word B m) → ℝ := f ∘ pad
  refine Eq.trans ?_ (((h.words t hl hc).image.mean g).trans ((r.mean t g η).symm.trans ?_))
  · exact congrArg _ (funext fun w => hf _ _ (by
      rintro (i|j) hj
      · rfl
      exact (Nat.not_lt_of_le (Nat.succ_pos j.val.1) hj).elim))
  refine congrArg _ (funext fun w => hf _ _ ?_)
  rintro (⟨z,d⟩|j) hj
  · exact congrFun (L.input_eq w z.property) d
  exact (Nat.not_lt_of_le (Nat.succ_pos j.val.1) hj).elim

theorem mean (hl : R.Separate)
    {η : Pattern 2 L.region} {ξ : Pattern 2 R.region}
    (hc : Agrees L k ρ.kernel r v η ξ) (c : Copies h r v ρ.kernel)
    (f : L.State B U → ℝ) :
    ((v.book t).law ξ).mean (f ∘ h.project b) = ((r.book t).law η).mean f :=
  (c.relates t η ξ (h.first t hl hc)).mean f

end Extends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
