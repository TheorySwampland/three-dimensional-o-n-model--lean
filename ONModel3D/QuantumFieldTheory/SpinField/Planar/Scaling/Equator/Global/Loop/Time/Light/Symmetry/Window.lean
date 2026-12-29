module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Group
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.RectangleCollar
import Mathlib.Tactic.Linarith

/-! # Local tests on nested squares of the physical surface -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Set Metric Filter
open Lower.Contact (openSquare openSquare_open)
open UniqueCFT.Geometry.Wedge (mem_conjugate conjugate_inv conjugate_le conjugate_mono)
open UniqueCFT.GNS.Spectrum.Completion (Generated)

theorem square_bounded (z : ℂ) (r : ℝ) : Bornology.IsBounded (openSquare z r) :=
  isBounded_closedBall.subset (subset_closure.trans (Lower.Contact.closure_openSquare_ball z r))

theorem square_nonempty (z : ℂ) {r : ℝ} (hr : 0 < r) :
    (openSquare z r).Nonempty := ⟨z,by simp [openSquare,hr]⟩

theorem square_included (z : ℂ) {a b : ℝ} (hab : a < b) :
    openSquare z a ⊆ openSquare z b :=
  fun _ h => ⟨h.1.trans hab,h.2.trans hab⟩

theorem eventually_square {C : Set ℂ} (hC : Bornology.IsBounded C) :
    ∀ᶠ r : ℝ in atTop, C ⊆ openSquare 0 r := by
  obtain ⟨s,hs⟩ := hC.subset_ball 0
  filter_upwards [eventually_ge_atTop s] with r hr z hz
  have h := mem_ball.mp (hs hz)
  rw [dist_zero_right] at h
  simpa only [openSquare, Set.mem_ofPred_eq,Complex.zero_re,Complex.zero_im,sub_zero] using
    And.intro ((Complex.abs_re_le_norm z).trans_lt (h.trans_le hr))
      ((Complex.abs_im_le_norm z).trans_lt (h.trans_le hr))

theorem remote_square {C : Set ℂ} (hC : Bornology.IsBounded C) :
    ∃ r : ℝ, closure C ⊆ openSquare 0 r ∧ ∃ z : ℂ, Disjoint (openSquare z 2) (openSquare 0 r) := by
  obtain ⟨r,hr⟩ := (eventually_square hC.isCompact_closure.isBounded).exists
  refine ⟨r,hr,((r+3:ℝ):ℂ), Set.disjoint_left.mpr ?_⟩
  intro z hz hz'
  have h₁ := (abs_lt.mp hz.1).1
  have h₂ := (abs_lt.mp hz'.1).2
  rw [Complex.ofReal_re] at h₁
  rw [Complex.zero_re] at h₂
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}

/-- One operator with a prescribed inner square and an outer margin. -/
structure Test (M : Set ℂ → VonNeumannAlgebra H) where
  z : ℂ
  a : ℝ
  b : ℝ
  pos : 0 < a
  margin : a < b
  op : H →L[ℂ] H
  mem : op ∈ M (openSquare z a)

def Test.window (s : Test M) := openSquare s.z s.b

theorem Test.nonempty (s : Test M) : s.window.Nonempty :=
  square_nonempty _ (s.pos.trans s.margin)

theorem Test.isOpen (s : Test M) : IsOpen s.window := openSquare_open _ _

theorem Test.bounded (s : Test M) : Bornology.IsBounded s.window := square_bounded _ _

theorem Test.inside (s : Test M) (h : Generated M) : s.op ∈ M s.window :=
  h.mono (square_included _ s.margin) s.mem

/-- A reading contained in some bounded open window. -/
def Local (M : Set ℂ → VonNeumannAlgebra H) (A : H →L[ℂ] H) : Prop :=
  ∃ C : Set ℂ, IsOpen C ∧ Bornology.IsBounded C ∧ A ∈ M C

theorem Test.localOp (s : Test M) : Local M s.op :=
  ⟨_,openSquare_open _ _,square_bounded _ _,s.mem⟩

namespace Local

variable {A B : H →L[ℂ] H}

theorem test (h : Local M A) (hm : Generated M) : ∃ s : Test M, s.op = A := by
  obtain ⟨C,_,hb,ha⟩ := h
  obtain ⟨r,h₁,h₂⟩ := ((eventually_gt_atTop 0).and (eventually_square hb)).exists
  exact ⟨⟨0,r,r+1,h₁,lt_add_one _,A,hm.mono h₂ ha⟩,rfl⟩

theorem one (M : Set ℂ → VonNeumannAlgebra H) : Local M 1 :=
  ⟨∅,isOpen_empty,Bornology.isBounded_empty,one_mem _⟩

theorem joint (ha : Local M A) (hb : Local M B) (hm : Generated M) :
    ∃ C, IsOpen C ∧ Bornology.IsBounded C ∧ A ∈ M C ∧ B ∈ M C := by
  obtain ⟨C,hc,hc',hx⟩ := ha
  obtain ⟨D,hd,hd',hy⟩ := hb
  exact ⟨C ∪ D,hc.union hd,hc'.union hd',hm.mono subset_union_left hx,hm.mono subset_union_right hy⟩

theorem mul (ha : Local M A) (hb : Local M B) (hm : Generated M) : Local M (A*B) := by
  obtain ⟨C,hc,hc',hx,hy⟩ := ha.joint hb hm
  exact ⟨_,hc,hc',mul_mem hx hy⟩

theorem add (ha : Local M A) (hb : Local M B) (hm : Generated M) : Local M (A+B) := by
  obtain ⟨C,hc,hc',hx,hy⟩ := ha.joint hb hm
  exact ⟨_,hc,hc',add_mem hx hy⟩

theorem sub (ha : Local M A) (hb : Local M B) (hm : Generated M) : Local M (A-B) := by
  obtain ⟨C,hc,hc',hx,hy⟩ := ha.joint hb hm
  exact ⟨_,hc,hc',sub_mem hx hy⟩

theorem smul (ha : Local M A) (c : ℂ) : Local M (c • A) := by
  obtain ⟨C,hc,hc',hx⟩ := ha
  exact ⟨_,hc,hc',(M C).toStarSubalgebra.smul_mem hx c⟩

end Local

theorem conjugate_of_tests (hg : Generated M) (u : Motion H)
    (h : ∀ s : Test M, u.conjStarAlgEquiv s.op ∈ M s.window)
    (C : Set ℂ) (hc : IsOpen C) : conjugate u (M C) ≤ M C := by
  rw [conjugate_le]
  apply hg.generate _ _ hc
  intro z hz
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hc z hz
  refine ⟨openSquare z (r/8),openSquare_open _ _,by simp [openSquare,hr],?_⟩
  intro A hA
  let s : Test M := ⟨z,r/8,r/4,by linarith,by linarith,A,hA⟩
  have hs : s.window ⊆ C := by
    intro w hw
    apply hb
    exact (mem_closedBall.mp (Lower.Contact.closure_openSquare_ball z (r/4)
      (subset_closure hw))).trans_lt (by linarith)
  exact mem_conjugate.mpr (hg.mono hs (h s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
