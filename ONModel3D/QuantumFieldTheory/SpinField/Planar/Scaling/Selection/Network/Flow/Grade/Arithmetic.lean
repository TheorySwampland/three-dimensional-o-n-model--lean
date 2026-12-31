module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Zero

/-! The stationary congruence respects finite sums and products of the real label readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Letter.Stationary
open Filter Module Terminal Residue Residue.Fixed
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open Letter.Period.Magnetic.Germ (formal formal_sub)
open scoped Topology

variable {κ ι Λ : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {g : κ → (ι → ℝ) → ℝ}
    {Y : Λ → MvPowerSeries ι ℝ} {x y : Λ → (ι → ℝ) → ℝ}

open Letter.Period.Magnetic.Germ (formal_add formal_mul formal_sum realized)
open MvPowerSeries

variable {p q : MvPowerSeries ι ℝ} {f h : (ι → ℝ) → ℝ}

namespace Realizes

def quotient (Z : ι → MvPowerSeries ι ℝ) :=
  (Ideal.Quotient.mk (forceIdeal fun i => complexSeries ι (Z i))).comp (complexSeries ι).toRingHom

theorem eq (hf : Realizes Z p f) : quotient Z p = quotient Z (formal f) :=
  Ideal.Quotient.eq.mpr hf.2

theorem make (hf : AnalyticAt ℝ f 0) (he : quotient Z p = quotient Z (formal f)) :
    Realizes Z p f := ⟨hf,Ideal.Quotient.eq.mp he⟩

theorem constant (Z : ι → MvPowerSeries ι ℝ) (c : ℝ) :
    Realizes Z (algebraMap ℝ _ c) (fun _ => c) := by
  refine make analyticAt_const ?_
  rw [(realized analyticAt_const).unique (Reference.Substitution.Realizes.const c),c_eq_algebraMap]

theorem add (hf : Realizes Z p f) (hg : Realizes Z q h) :
    Realizes Z (p + q) (fun z => f z + h z) := by
  refine make (hf.1.add hg.1) ?_
  rw [formal_add hf.1 hg.1,map_add,map_add,hf.eq,hg.eq]

theorem mul (hf : Realizes Z p f) (hg : Realizes Z q h) :
    Realizes Z (p * q) (fun z => f z * h z) := by
  refine make (hf.1.mul hg.1) ?_
  rw [formal_mul hf.1 hg.1,map_mul,map_mul,hf.eq,hg.eq]

theorem sum [Fintype Λ] (hx : ∀ i, Realizes Z (Y i) (x i)) :
    Realizes Z (∑ i, Y i) (fun z => ∑ i, x i z) := by
  refine make (Finset.analyticAt_fun_sum _ fun i _ => (hx i).1) ?_
  rw [formal_sum (fun i => (hx i).1),map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => (hx i).eq

theorem prod (hx : ∀ i, Realizes Z (Y i) (x i)) (s : Finset Λ) :
    Realizes Z (∏ i ∈ s, Y i) (fun z => ∏ i ∈ s, x i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    simpa only [map_one] using constant Z 1
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact (hx i).mul ih

end Realizes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
