module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Separate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.DualCut
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Record

/-! The past dual of a q-th moment is a valid external test at smoothing order qk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant
open Cumulant.Model (sites Param IsFace Apart kernel)
open Mirror.Merge (radius Reads Levels)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {p : ℤ} {P : Param} {l r k q : ℕ} {i : ι} {D : Finset ι}

variable [Fintype ι] {z : ι → Site} {a b : Fin N} {β : ℝ} {Z : SpinConfiguration N → ℝ}
  {hm : ∀ v, MeasurePreserving (Model.move v) ν.toMeasure ν.toMeasure}

theorem probes (h : Threshold.BoundaryState β ν) (hp : P.Fits) (ht : Room P ι)
    (hQ : (rated P k).Fits) (hk : P.K = k*q)
    (hd : q*(Fintype.card ι+1) ≤ 2*P.d) (hx : ∀ U, Zone P.M P.L p (shifted x z U))
    (hz : Dual ν.toMeasure q Z) (he : Measurable[past N p] Z) :
    ((scene P a b ν hm x z ∅ (fun _ => 0)).relax (rated P k).gain).Probes Z := by
  intro U
  refine ⟨hz.tame,hz.pairs hd,past N p,he,fun l r hr hrl hj => ?_⟩
  have hs := Real.sqrt_pos.mpr (hQ.gain_pos l)
  have hs' := Real.sqrt_le_one.mpr (hQ.gain_le l)
  have hi := (one_le_inv₀ hs).mpr hs'
  refine ⟨_,_,one_le_pow₀ (n := q-1) hi,pow_pos hs q,test_charge hz.order hs,
    hz.tail hs,fun C i _ hf T hd F A hF hA G B hG => ?_⟩
  exact separate h hp ht hQ hz.order hk (hx U) hr hrl hj hf hd hF hA (G := G) (B := B)
    fun j hj => by cases j <;> exact hG _ hj

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
