module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Moving

/-! The two mediator shapes vary jointly with all three consecutive
scale ratios. Each ratio keeps its own limiting end. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Scaling Scaling.Collision Filter
open Estimate (Pair)
open Weak (Safe End first moving)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {ι : Type} {l : Filter ι} {p s t q : ι → ℝ} {A B C : End} {P X Y Q : Pair}

theorem combo_limit (h : Quad.Data ν S z μ Δ α) (hr : Ratios l p s t q A B C)
    (hP : Safe P) (hX : Safe X) (hY : Safe Y) (hQ : Safe Q) :
    Tendsto (fun a : ι × (Pair × Pair) =>
      Ordered.combo ν z α (p a.1) (s a.1) (t a.1) (q a.1) P a.2.1 a.2.2 Q)
      (l ×ˢ 𝓝 (X,Y)) (𝓝 (triple (first ν z α) A B C P X Y Q)) := by
  have hi : Tendsto Prod.fst (l ×ˢ 𝓝 (X,Y)) l := tendsto_fst
  have he : Tendsto Prod.snd (l ×ˢ 𝓝 (X,Y)) (𝓝 (X,Y)) := tendsto_snd
  have ha := moving h (hr.left.comp hi) tendsto_const_nhds he.fst_nhds hP hX
  have hb := moving h (hr.middle.comp hi) he.fst_nhds he.snd_nhds hX hY
  have hc := moving h (hr.right.comp hi) he.snd_nhds tendsto_const_nhds hY hQ
  exact (ha.mul hb).mul hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
