module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Disclosure

/-! The finite missing-site equation is triangular in the coefficient.
The common full readings and the reciprocal likelihood stabilize rapidly.
Each lower-order punctured reading can therefore be replaced before
applying the equation at the required order. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

open Reading.Orbit renaming weight → stageWeight

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {ι : Type*} [DecidableEq ι] {h : Row ι hk}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem adjusted_close (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T)
    (i : Site) (f : regular hk) (d : ι →₀ ℕ) :
    Close (fun n => adjust e i (finiteWeights e h h₀ n) (cubes.box n) f d)
      (fun _ => adjusted e i T f d) :=
  close_adjust (fun a g => he.close_input hh hT (.refl (fun _ => g)) a) i f d

theorem deleted_close (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0} {i : Site}
    (hU : Approaches (finiteWeights e h h₀) (puncture i) U)
    (f : regular hk) (d : ι →₀ ℕ) :
    Close (fun n => read (finiteWeights e h h₀ n) (puncture i n) f d)
      (fun _ => U d f) := by
  let w := finiteWeights e h h₀
  obtain ⟨R,hR,hc⟩ := he.approaches hh h₀
  have hfull : Predicts w cubes.box R := predicts_of_close hc
  obtain ⟨V,hV⟩ := hfull.deleted i
  have heq : U = V := funext fun a =>
    hU.determined hV.approaches (d := a) (.of_forall fun _ _ _ => rfl)
  subst V
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    let one : regular hk := ⟨_,regular_one e⟩
    let X (a : (ι →₀ ℕ) × (ι →₀ ℕ)) n :=
      times (adjust e i (w n) (cubes.box n) one a.1) (read (w n) (puncture i n) f a.2)
    let Y (a : (ι →₀ ℕ) × (ι →₀ ℕ)) :=
      times (adjusted e i R one a.1) (U a.2 f)
    have hs : Close (fun n => ∑ a ∈ earlier d, X a n) (fun _ => ∑ a ∈ earlier d, Y a) := by
      refine Close.sum _ X (fun a _ => Y a) ?_
      intro a ha
      have h₁ := adjusted_close he hh hR i one a.1
      have h₂ := ih _ (earlier_mem ha).2
      exact h₁.product h₂ (h₁.moderate (.const _)) (h₂.moderate (.const _))
    let L := adjusted e i R f d - ∑ a ∈ earlier d, Y a
    have hdiff : Close
        (fun n => adjust e i (w n) (cubes.box n) f d - ∑ a ∈ earlier d, X a n)
        (fun _ => L) :=
      (adjusted_close he hh hR i f d).sub hs
    have ht := (disclosure he hh i).product hdiff (disclosed_moderate e i)
      (hdiff.moderate (.const L))
    obtain ⟨j,hj⟩ := cubes.cover {i}
    intro p hp D
    refine (ht p hp D).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    have hi := singleton_subset_iff.mp (hj.trans (cubes.increase hn))
    simp only [Pi.sub_apply,productSeq]
    unfold puncture
    rw [LocalTest.deleted_formula (w n) hi f d,hfull.deleted_formula hV f d]
    exact (Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (weight_one ..))
      (moment_nonneg ..))).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
