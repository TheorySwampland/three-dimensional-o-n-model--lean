module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Sparse.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Sparse

/-! Sparse local marks with infinite-volume calibration and a finite ambient free law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open MeasureTheory Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Block
open Gap.Report (Test)
open QFTInfra.Foundation Height.Distance
open scoped Classical

/-- The local mark parameters use the free limiting state, and the joint draw uses a
finite free volume containing the full reference box of each selected site. -/
def SparseControl (ν : Grid.Law) (ε ξ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (N : Nets) (W : Grid.Window) (r : ℕ) (ω : Nets.Sample)
    (b : Bool) (w : Point 2) (j : I → Nets.Label) (A : Site → Finset I) (c : Site) (L : ℕ)
    (D Λ : Finset Site), (D : Set Site).Pairwise (fun v u => 64 < ‖v - u‖) →
    (∀ v ∈ D, move (center c L v) (box (4 * (5 * width L))) ⊆ Λ) →
    0 < N.D → N.length b * N.D ≤ width L →
    (∀ v ∈ D, Panel N r ω b j (A v) c L v) →
    (∀ v ∈ D, ∀ J ∈ pinsets v, smallAt N W ν r ω b j (A v) c L v w J ≤ ξ) →
    (∫ p : Draw Height.Table I, ∏ v ∈ D, localMark N W ν r ω b j (A v) c L v w p.2 p.1
      ∂(XY.freeLaw betaChi Λ).toMeasure.prod (Height.uniform.prod (Grid.noise I))) ≤ ε ^ D.card

private theorem product_test {I : Type} [Fintype I] (F : Site → Input I → Observable)
    (hm : ∀ v, Measurable (Function.uncurry (F v)))
    (hr : ∀ v η σ, F v η σ ∈ Set.Icc (0 : ℝ) 1) (D : Finset Site) :
    Test (fun p : Draw Height.Table I => ∏ v ∈ D, F v p.2 p.1) 1 := by
  refine ⟨Finset.measurable_fun_prod _ fun v _ =>
    (hm v).comp (measurable_snd.prodMk measurable_fst), fun p => ?_⟩
  rw [abs_of_nonneg (Finset.prod_nonneg fun v _ => (hr v p.2 p.1).1)]
  exact Finset.prod_le_one₀ (fun v _ => (hr v p.2 p.1).1) fun v _ => (hr v p.2 p.1).2

theorem sparseControl {ν : Grid.Law} (_hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ SparseControl ν ε ξ := by
  obtain ⟨C, hC, hCompare⟩ := comparison ht
  let ξ := ε / (C * pinCost)
  have hξ : 0 < ξ := div_pos hε (mul_pos hC pinCost_pos)
  refine ⟨ξ, hξ, ?_⟩
  intro I _ N W r ω b w j A c L D Λ hd hΛ hD hs ha he
  let π := Height.uniform.prod (Grid.noise I)
  let μ := (XY.freeLaw betaChi Λ).toMeasure
  let F := fun v => localMark N W ν r ω b j (A v) c L v w
  have hn (v) (hv : v ∈ D) (i) (hi : i ∈ A v) : Near c L v (N.point ω (j i)) := by
    obtain ⟨x, hx, hx'⟩ := (ha v hv).incident i hi
    exact near_of_meets ((ha v hv).fits _) hx hx'
  have hm (v) : Measurable (Function.uncurry (F v)) :=
    localMark_measurable (c := c) (L := L) (v := v) N W ν r ω b j (A v) w
  have hr (v η σ) : F v η σ ∈ Set.Icc (0 : ℝ) 1 :=
    localMark_range (c := c) (L := L) (v := v) N W ν r ω b j (A v) w η σ
  have hMarks : Marks π c L D F (pinCost * ξ) :=
    ⟨fun v _ => hm v, fun v _ => hr v,
      fun v hv => (ha v hv).localMark_support W ν w,
      independent N ω b w j A hd hD hs hn (fun v _ => hm v)
        (fun v _ => localMark_uses (c := c) (L := L) (v := v) N W ν r ω b j (A v) w),
      fun v hv => localMark_mean W ν w N r ω b j (A v) c L v hξ.le (he v hv)⟩
  have hmul : C * (pinCost * ξ) = ε := by
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (mul_pos hC pinCost_pos).ne'
  have hi := (product_test F hm hr D).integrable (μ.prod π)
  refine (integral_prod _ hi).trans_le ?_
  simp_rw [hMarks.factor]
  refine (hCompare L c D Λ hd hΛ (Block.average π F) (fun _ hv => hMarks.bounded hv)
    (fun _ hv => hMarks.localize hv)).trans ?_
  rw [← hmul, ← Finset.prod_const (s := D) (C * (pinCost * ξ))]
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC.le
    (integral_nonneg fun _ => abs_nonneg _)) ?_
  intro v hv
  apply mul_le_mul_of_nonneg_left _ hC.le
  simp_rw [abs_of_nonneg (hMarks.nonneg hv _)]
  exact hMarks.small v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end
