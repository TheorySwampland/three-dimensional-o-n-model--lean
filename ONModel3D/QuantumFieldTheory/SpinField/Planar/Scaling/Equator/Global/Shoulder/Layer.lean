module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Crown.Definition

/-! Read one dyadic shell. The inner shoulder is already filled, and
the outer shoulder still has the original lower cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

namespace Read

open Tent Crown
variable {S : Finset Sweep.Site → ℝ} {x L d K M b α : ℝ} {j : ℕ}
    {f p : ℝ → ℝ}

def tail (f : ℝ → ℝ) (L d K M x : ℝ) (j : ℕ) :=
  belt f L d K M x ∩ {z : ℂ | node d j ≤ |z.re-x|}

def band (f : ℝ → ℝ) (L d K M x : ℝ) (j : ℕ) :=
  belt f L d K M x ∩ {z : ℂ | |z.re-x| ∈ Ico (node d j) (node d (j+1))}

def rest (S : Finset Sweep.Site → ℝ) (f : ℝ → ℝ) (L d K M x : ℝ) (j : ℕ) :=
  fee S (frame f x d K M) (tail f L d K M x j) (cut f L d M x j)

theorem window_tail (f : ℝ → ℝ) (L d K M x : ℝ) (j : ℕ) :
    Sweep.Window (tail f L d K M x j) :=
  inside (window_belt ..) (isClosed_le continuous_const
    (Complex.continuous_re.sub continuous_const).abs).measurableSet

theorem window_band (f : ℝ → ℝ) (L d K M x : ℝ) (j : ℕ) :
    Sweep.Window (band f L d K M x j) :=
  inside (window_belt ..) (measurableSet_Ico.preimage
    (Complex.continuous_re.sub continuous_const).abs.measurable)

theorem start (S : Finset Sweep.Site → ℝ) (f : ℝ → ℝ) (L d K M x : ℝ) :
    rest S f L d K M x 0 = fee S (frame f x d K M) (belt f L d K M x) (cut f L d M x 0) := by
  have hh : tail f L d K M x 0 = belt f L d K M x := by
    apply inter_eq_left.mpr
    exact fun z _ => by change node d 0 ≤ |z.re-x|; rw [node_zero]; exact abs_nonneg _
  rw [rest,hh]

theorem step (hs : Submodular S) (he : ExteriorMonotone S) (hd : 0 < d)
    (hl : ∀ u, |u-x| < d → graph f L d (-M) x u ≤ graph f L d M x u) (K : ℝ) (j : ℕ) :
    rest S f L d K M x j - rest S f L d K M x (j+1) ≤
    fee S (frame f x d K M) (band f L d K M x j) (cut f L d M x j) := by
  let P := frame f x d K M
  let Y := tail f L d K M x (j+1)
  let X := band f L d K M x j
  let A := cut f L d M x j
  have hp : Sweep.Window P := window_frame ..
  have hx : Sweep.Window X := window_band ..
  have hy : Sweep.Window Y := window_tail ..
  have hm := (node_strict hd).monotone (Nat.le_succ j)
  have hxp : X ⊆ P := fun _ hz => hz.1.1
  have hyp : Y ⊆ P := fun _ hz => hz.1.1
  have hxy : Disjoint X Y := disjoint_left.mpr fun _ hx hy => hx.2.2.not_ge hy.2
  have hac : A \ Y = A := by
    have ha : Disjoint A Y := by
      refine disjoint_left.mpr ?_
      intro z hz hu
      change z.im < Section.base f L d M x j z.re at hz
      rw [Section.base,ite_eq_right (not_lt.mpr (hm.trans hu.2))] at hz
      exact hz.not_ge hu.1.2.1
    grind
  have hxy' : tail f L d K M x j = X ∪ Y := by
    ext z
    change (_ ∧ node d j ≤ |z.re-x|) ↔ (_ ∧ _ ∈ Ico _ _) ∨ (_ ∧ node d (j+1) ≤ |z.re-x|)
    rw [mem_Ico]
    grind

  have hnext : fee S P Y (A ∪ X) ≤ rest S f L d K M x (j+1) := by
    refine localize hs he hp hp hy hy ((measurable_cut ..).union hx.measurable)
      (measurable_cut ..) (Subset.refl _) (Subset.refl _) hyp ?_
    intro z hz _
    have hu := hl z.re hz.1
    change z.im < Section.base f L d M x (j+1) z.re ↔
      z.im < Section.base f L d M x j z.re ∨
      (z ∈ P ∧ graph f L d (-M) x z.re ≤ z.im ∧ z.im < graph f L d M x z.re) ∧
      |z.re-x| ∈ Ico (node d j) (node d (j+1))
    simp only [Section.base,mem_Ico]
    grind
  rw [rest,hxy',divide S hxp hyp hxy,hac]
  exact sub_le_iff_le_add.mpr (add_le_add le_rfl hnext)

end Read

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
