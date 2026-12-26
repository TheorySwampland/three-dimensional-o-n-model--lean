module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.First
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Iterate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Inner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Outer

/-! The same limiting reading holds while both shapes move. Taking
the scale limit first in this joint convergence then gives continuity
in the two shapes for each fixed end. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Scaling Scaling.Collision Filter
open Estimate (Pair)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {ι : Type*} {l : Filter ι} {X Y : ι → Pair} {a : ι → ℝ} {P Q : Pair}

theorem Safe.eventually (hp : Safe P) : ∀ᶠ x in 𝓝 P, Safe x := by
  have hsep : ∀ᶠ x : Pair in 𝓝 P, x.1 ≠ x.2 :=
    (continuous_fst.continuousAt.ne_iff_eventually_ne continuous_snd.continuousAt).mp hp.1
  exact hsep.and (((continuous_fst.tendsto P).eventually_ne hp.2.1).and
    ((continuous_snd.tendsto P).eventually_ne hp.2.2))

theorem moving (h : Quad.Data ν S z μ Δ α) {A : End} (ha : Tendsto a l A.F)
    (hx : Tendsto X l (𝓝 P)) (hy : Tendsto Y l (𝓝 Q)) (hp : Safe P) (hq : Safe Q) :
    Tendsto (fun i => Ordered.m ν z α (a i) (X i) (Y i)) l (𝓝 (first ν z α A P Q)) := by
  have ht := ha.mono_right A.small
  have h₀ := (first_limit h A hp hq).comp ha
  have h₁ := Weak.inner h ht tendsto_const_nhds hx tendsto_const_nhds hq.2.1 hq.2.2 h₀
  exact outer h ht hx tendsto_const_nhds hy hq.2.1 hq.2.2 h₁

theorem first_continuous (h : Quad.Data ν S z μ Δ α) (A : End) (hp : Safe P) (hq : Safe Q) :
    ContinuousAt (fun x : Pair × Pair => first ν z α A x.1 x.2) (P,Q) := by
  have hx : Tendsto Prod.fst (𝓝 (P,Q) ×ˢ A.F) (𝓝 (P,Q)) := tendsto_fst
  have ht := moving h (A := A) tendsto_snd hx.fst_nhds hx.snd_nhds hp hq
  refine recover (f := fun x : Pair × Pair => fun r => Ordered.m ν z α r x.1 x.2)
    (M := A.F) (ht.mono_left curry_le_prod) ?_
  filter_upwards [(continuous_fst.tendsto (P,Q)).eventually hp.eventually,
    (continuous_snd.tendsto (P,Q)).eventually hq.eventually] with x hp' hq'
  exact first_limit h A hp' hq'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
