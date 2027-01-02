module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Pinned.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Reverse
import Mathlib.Tactic.Linarith

/-! Only the designated distant points need an extra change of reading. Separation bounds their number by the size of the designated set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Pinned

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)

open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Survey (district)

variable {P D r : ℕ} {H G J : ℝ} {T : Finset Signal.Mark}
    (hr : Expense.Record K g j p)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)
    (hb : Baseline U s (-(j:ℤ))) (x : X)
    (hc : Consistent U s (-(j:ℤ)))
local notation "H₀" => thickness 4 j
local notation "Q₀" => TreeJet.table hb S x
local notation "L₀" => fun i : Index p => Middle.leg K g mark hb S x c (p.get i)
local notation "L₁" => fun i : Index p => Density.Graph.Measure.pinned K g mark hb S x c T (p.get i)
local notation "M₀" => signal h mark U s j x
local notation "zone₀" => (StatisticalMechanics.move c (box r) : Set Site)

def targets (g : ℕ) (c : Site) (p : List Signal.Mark) (T : Finset Signal.Mark) :=
  univ.filter (fun i : Index p => p.get i ∈ T ∧ distant g c (p.get i))

local notation "E₀" => targets g c p T

theorem mem {i : Index p} : i ∈ E₀ ↔ p.get i ∈ T ∧ distant g c (p.get i) := by
  simp only [targets,mem_filter,mem_univ,true_and]

include hr

theorem count : (E₀).card ≤ T.card := by
  refine card_le_card_of_injOn (fun i => p.get i) (fun _ hi => (mem.mp hi).1) ?_
  intro i _ b _ he
  by_contra hn
  have hf := hr.parcel.gaps.2.2.1 i b hn
  change p.get i = p.get b at he
  rw [he,sub_self,norm_zero,mul_zero] at hf
  linarith only [hf,Nat.cast_nonneg (α := ℝ) (p.get b).2.1]

include h in
theorem split :
    (∏ i, (L₁) i) =
      (∏ i ∈ univ \ E₀, (L₀) i) * ∏ i ∈ E₀, M₀ i := by
  rw [← prod_sdiff (f := L₁) (subset_univ E₀)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
  · by_cases ht : p.get i ∈ T
    · have hd : ¬ distant g c (p.get i) :=
        fun hd => (mem_sdiff.mp hi).2 (mem.mpr ⟨ht,hd⟩)
      exact (Density.Graph.Measure.pinned_of_mem K g mark hb S x c ht (Finite.site h i)).trans
        ((leg_eq hr h mark x hb i).trans (ite_eq_right hd)).symm
    exact Density.Graph.Measure.pinned_of_notMem K g mark hb S x c ht
  exact Density.Graph.Measure.pinned_of_mem K g mark hb S x c (mem.mp hi).1 (Finite.site h i)

include h in
theorem external (hz : ∀ i : Index p, 4*(r:ℝ) ≤ ‖c-(p.get i).1‖)
    (Y : (↥S → A) → Direction) (hy : Guard k 1 zone₀ Y H)
    (i : Index p) (hi : i ∈ E₀) :
    Local (district m g H₀ (p.get i) H₀ : Set Site)ᶜ
      ((∏ b ∈ univ \ E₀, (L₀) b) * Y) := by
  refine Condition.functions_mul ?_ (fun u v he => hy.region u v fun t ht =>
    he _ fun hp => disjoint_left.mp (zone hr (mem.mp hi).2 (hz i)) ht hp)
  intro u v he
  rw [Finset.prod_apply,Finset.prod_apply]
  refine prod_congr rfl fun b hb' => ?_
  have hn : b ≠ i := fun he => (mem_sdiff.mp hb').2 (he.symm ▸ hi)
  have ht := (Finite.exterior (hb := hb) (c := c) (x := x) (mark := mark)
    le_rfl hr h hn (Strip.outset H₀)).2
  rw [show (Strip.outset H₀).outer = H₀ by unfold Strip.outer Strip.outset; dsimp; omega] at ht
  exact ht u v he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Pinned
end
