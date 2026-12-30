module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Wick
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Append
import Mathlib.Tactic.Linarith

/-! A magnetic word with some points in a compact set and some fixed outer
points has one integrable bound in the first group of points. The bound is
a section of the Wick envelope for all points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation (Point Config)
open Reheat.Integral (edge pairs envelope wick)
open Length (Band)

variable {m n : ℕ}

theorem edge_mono {B B' : ℝ} (h : B ≤ B') (u : Point 2 × Point 2) : edge B u ≤ edge B' u :=
  mul_le_mul_of_nonneg_right h (by positivity)

theorem edge_const {B B' : ℝ} (hB : 0 ≤ B') (h : B ≤ B') (u : Point 2 × Point 2) : B ≤ edge B' u :=
  h.trans (le_mul_of_one_le_right hB (le_add_of_nonneg_right (by positivity)))

/-- Some configuration of the outer points gives an integrable section. -/
theorem section_integrable {K : Set (Point 2)} (hK : IsCompact K) (hp : 0 < volume K)
    (m n : ℕ) (B : ℝ) : ∃ Y : Config 2 n,
      Integrable ((Integral.box K m).indicator
        fun x : Config 2 m => pairs (edge B) Finset.univ (Fin.append x Y)) := by
  have h := envelope hK hp (m+n) B
  have hs := (Stress.Multiple.Expansion.Window.Block.append_volume
    (n := m) (m := n)).integrable_comp_of_integrable h
  have hY := hs.prod_left_ae
  have hpos : 0 < volume (Integral.box K n) := by
    rw [Integral.box,volume_pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => hp.ne')
  obtain ⟨Y,hY,hm⟩ := (hY.and_frequently (frequently_ae_mem_iff.mpr hpos.ne')).exists
  refine ⟨Y,hY.congr (.of_forall fun x => ?_)⟩
  have he : Fin.append x Y ∈ Integral.box K (m+n) ↔ x ∈ Integral.box K m := by
    constructor
    · intro hx i _
      simpa only [Fin.append_left] using hx (Fin.castAdd n i) trivial
    · intro hx i _
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact hx j trivial
      · rw [Fin.append_right]; exact hm j trivial
  by_cases hx : x ∈ Integral.box K m
  · simp only [Function.comp_apply]
    rw [Set.indicator_of_mem (he.mpr hx),Set.indicator_of_mem hx]
  · simp only [Function.comp_apply]
    rw [Set.indicator_of_notMem (mt he.mp hx),Set.indicator_of_notMem hx]

/-- The bound of a mixed word when all pairs with an outer point are bounded
by a constant. -/
theorem mixed_wick (β : Band) (t : Spacing) (l : Fin (m+n) → Fin 2) (u : Fin m → Site)
    (w : Fin n → Site) (x : Config 2 m) (Y : Config 2 n) {B B' : ℝ} (hB : 0 ≤ B') (hBB : B ≤ B')
    (hin : ∀ i j, i ≠ j → t.val^2 * twoPoint (XY.freeState β) (u j - u i) ≤ edge B (x i,x j))
    (hout : ∀ i k, t.val^2 * twoPoint (XY.freeState β) (w k - u i) ≤ B')
    (hself : ∀ k k', k ≠ k' → t.val^2 * twoPoint (XY.freeState β) (w k' - w k) ≤ B') :
    |t.val^(m+n) * spinMoment (XY.freeState β) l (Fin.append u w)| ≤
      pairs (edge B') Finset.univ (Fin.append x Y) := by
  have hneg (v : Site) : twoPoint (XY.freeState β) (-v) = twoPoint (XY.freeState β) v :=
    (Length.Return.Active.band β).twoPoint_neg v
  refine wick β t l _ (fun i j => edge B' (Fin.append x Y i,Fin.append x Y j))
    (fun i j => mul_nonneg hB (by positivity)) fun i j => ?_
  refine Fin.addCases (fun i' => ?_) (fun k => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun k' => ?_) j <;> intro hij
  · simp only [Fin.append_left]
    exact (hin i' j' fun he => hij (congrArg _ he)).trans (edge_mono hBB _)
  · simp only [Fin.append_left,Fin.append_right]
    exact (hout i' k').trans (edge_const hB le_rfl _)
  · simp only [Fin.append_left,Fin.append_right]
    rw [← hneg,neg_sub]
    exact (hout j' k).trans (edge_const hB le_rfl _)
  · simp only [Fin.append_right]
    exact (hself k k' fun he => hij (congrArg _ he)).trans (edge_const hB le_rfl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
