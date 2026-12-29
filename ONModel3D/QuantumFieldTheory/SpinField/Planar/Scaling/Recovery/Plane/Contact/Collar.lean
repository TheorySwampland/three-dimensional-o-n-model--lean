module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.RectangleCollar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two separated planar windows have rectangular collars whose
six associated footprint projections are continuous at the same parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Critical Metric Set UniqueCFT.Entropy.Sweep
open Scaling.Equator.Loop.Time.Lower.Contact
  (openSquare squareUnion squareUnion_open squareUnion_window separated_rectangular_collars)

theorem squareUnion_mono (S : Finset ℂ) : Monotone (squareUnion S) := by
  intro r s hrs
  exact iUnion₂_mono fun _ _ _ h => ⟨h.1.trans_le hrs,h.2.trans_le hrs⟩

/-- A positive radius difference gives a collar even around the closure. -/
theorem thickening_squareUnion_closure (S : Finset ℂ) {r s d : ℝ} (hd : d ≤ s-r) :
    thickening d (closure (squareUnion S r)) ⊆ squareUnion S s := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  rw [squareUnion,Finset.closure_biUnion] at hy
  obtain ⟨z,hz,hy⟩ := mem_iUnion₂.mp hy
  let C : Set ℂ := {w | |w.re-z.re| ≤ r ∧ |w.im-z.im| ≤ r}
  have hC : IsClosed C :=
    (isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
      (isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const)
  have hsub : openSquare z r ⊆ C := fun _ h => ⟨h.1.le,h.2.le⟩
  have hy' : y ∈ C := closure_minimal hsub hC hy
  rw [dist_eq_norm] at hxy
  have hre := (Complex.abs_re_le_norm (x-y)).trans_lt hxy
  have him := (Complex.abs_im_le_norm (x-y)).trans_lt hxy
  rw [Complex.sub_re] at hre
  rw [Complex.sub_im] at him
  refine mem_iUnion₂.mpr ⟨z,hz,?_,?_⟩
  · calc
      |x.re-z.re| = |(x.re-y.re)+(y.re-z.re)| := by ring_nf
      _ ≤ |x.re-y.re|+|y.re-z.re| := abs_add_le _ _
      _ < d+r := add_lt_add_of_lt_of_le hre hy'.1
      _ ≤ s := by linarith only [hd]
  · calc
      |x.im-z.im| = |(x.im-y.im)+(y.im-z.im)| := by ring_nf
      _ ≤ |x.im-y.im|+|y.im-z.im| := abs_add_le _ _
      _ < d+r := add_lt_add_of_lt_of_le him hy'.2
      _ ≤ s := by linarith only [hd]

theorem closure_squareUnion_subset (S : Finset ℂ) {r s : ℝ} (hrs : r < s) :
    closure (squareUnion S r) ⊆ squareUnion S s :=
  (self_subset_thickening (sub_pos.mpr hrs) _).trans (thickening_squareUnion_closure S le_rfl)

/-- The closed inner window shrinks when the common parameter increases. -/
def collarInner (S : Finset ℂ) (r t : ℝ) : Set ℂ :=
  closure (squareUnion S ((3/2-t/4)*r))

/-- The open outer window grows when the common parameter increases. -/
def collarOuter (S : Finset ℂ) (r t : ℝ) : Set ℂ :=
  squareUnion S ((3/2+t/4)*r)

theorem collarInner_antitone (S : Finset ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Antitone (collarInner S r) :=
  fun _ _ h => closure_mono (squareUnion_mono S
    (mul_le_mul_of_nonneg_right (by linarith only [h]) hr))

theorem collarOuter_monotone (S : Finset ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Monotone (collarOuter S r) :=
  fun _ _ h => squareUnion_mono S (mul_le_mul_of_nonneg_right (by linarith only [h]) hr)

theorem collarInner_window (S : Finset ℂ) (r t : ℝ) : Window (collarInner S r t) :=
  ⟨isClosed_closure.measurableSet,(squareUnion_window _ _).bounded.closure⟩

theorem collarOuter_window (S : Finset ℂ) (r t : ℝ) : Window (collarOuter S r t) :=
  squareUnion_window _ _

private theorem collar_bounds (S : Finset ℂ) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1) :
    squareUnion S r ⊆ collarInner S r t ∧
      closure (collarInner S r t) ⊆ collarOuter S r t ∧
      closure (collarOuter S r t) ⊆ closure (squareUnion S (2*r)) := by
  refine ⟨(squareUnion_mono S ?_).trans subset_closure,?_,closure_mono (squareUnion_mono S ?_)⟩
  · simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 3/2-t/4 by linarith only [ht.2]) hr.le
  · rw [collarInner,closure_closure]
    exact closure_squareUnion_subset S
      (mul_lt_mul_of_pos_right (by linarith only [ht.1]) hr)
  · exact mul_le_mul_of_nonneg_right (by linarith only [ht.2]) hr.le

/-- Fit separated rectangular collars between two compact windows and
their prescribed open enlargements. The same parameter is regular for
all six associated records. -/
theorem exists_rectangular_parameter (μ : FieldLaw 2) {A B X Y : Set ℂ}
    (hA : Window A) (hB : Window B) (hX : IsOpen X) (hY : IsOpen Y)
    (hi : closure A ⊆ X) (hj : closure B ⊆ Y) (hd : Disjoint (closure X) (closure Y)) :
    ∃ (S T : Finset ℂ) (r q t : ℝ), 0 < r ∧ 0 < q ∧ t ∈ Ioo (0:ℝ) 1 ∧
      closure A ⊆ collarInner S r t ∧ closure B ⊆ collarInner T q t ∧
      closure (collarInner S r t) ⊆ collarOuter S r t ∧
      closure (collarInner T q t) ⊆ collarOuter T q t ∧
      closure (collarOuter S r t) ⊆ X ∧ closure (collarOuter T q t) ⊆ Y ∧
      Disjoint (closure (collarOuter S r t)) (closure (collarOuter T q t)) ∧
      t ∉ exceptional μ (collarOuter S r) ∧ t ∉ exceptional μ (collarOuter T q) ∧
      t ∉ exceptional μ (fun s => collarOuter S r s \ collarInner S r s) ∧
      t ∉ exceptional μ (fun s => collarOuter T q s \ collarInner T q s) ∧
      t ∉ exceptional μ (fun s => (collarOuter S r s \ collarInner S r s) ∪
        (collarOuter T q s \ collarInner T q s)) ∧
      t ∉ exceptional μ (fun s => (collarInner S r s ∪ collarInner T q s)ᶜ) := by
  obtain ⟨S,T,r,q,hr,hq,hAS,hBT,_,_,hSX,hTY,hST⟩ :=
    separated_rectangular_collars hA hB hX hY hi hj hd
  obtain ⟨t,ht,h₁,h₂,h₃,h₄,h₅,h₆⟩ := exists_collar_parameter μ
    (collarInner_antitone S hr.le) (collarInner_antitone T hq.le)
    (collarOuter_monotone S hr.le) (collarOuter_monotone T hq.le) zero_lt_one
  obtain ⟨hSA,hSi,hSo⟩ := collar_bounds S hr ht
  obtain ⟨hTB,hTi,hTo⟩ := collar_bounds T hq ht
  exact ⟨S,T,r,q,t,hr,hq,ht,hAS.trans hSA,hBT.trans hTB,hSi,hTi,hSo.trans hSX,hTo.trans hTY,
    hST.mono hSo hTo,h₁,h₂,h₃,h₄,h₅,h₆⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
