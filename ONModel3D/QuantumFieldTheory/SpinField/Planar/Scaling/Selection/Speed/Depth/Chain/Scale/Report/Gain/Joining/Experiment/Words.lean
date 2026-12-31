module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Start

/-! The estimates on enlarged boxes imply convergence of every cylinder
to the same stationary law. No diagonal extraction is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m M L₀ : ℕ} {a a₀ : Bounds} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {d D c C e E : ℝ}

open Carrier.Contact (Words)
open Meet.Taylor (table)

variable {p : ℕ → Letters A} {q : Letters A} {hp : ∀ i, Trace.Strict (p i)}
    {hq : Trace.Strict q} {B : ℝ}

omit [Nonempty A] in
theorem words (h : Precision.Boxes hp hq B M) (hB : 1 < B) (hM : 0 < M) :
    Words atTop p q := by
  intro S x
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box S).exists
  obtain ⟨C,_,hc⟩ := h N (Nat.cast_nonneg _)
  let f : (↥S → A) → ℝ := fun y => if y = x then 1 else 0
  let g := f ∘ Meet.Reading.project hN
  have he (r : Letters A) (hr : Trace.Strict r) :
      (table r hr (box N)).mean g = entries r S x := by
    refine (Trace.entries_project r hN f).trans ?_
    simp only [f,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have hb := one_lt_pow₀ hB hM.ne'
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_le_one.trans hb.le)) (inv_lt_one_of_one_lt₀ hb)).const_mul C
  rw [mul_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with i hi
  have hn : N ≤ ⌈(N:ℝ)*(1+(i:ℝ))⌉₊ := Nat.cast_le.mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg i))).trans
      (Nat.le_ceil _))
  have hm := hc i N hn (f := g) zero_le_one (fun y => by
    unfold g Function.comp f
    split <;> simp)
  rw [he,he,one_mul] at hm
  rw [Real.dist_eq]
  exact hm.trans_lt hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
