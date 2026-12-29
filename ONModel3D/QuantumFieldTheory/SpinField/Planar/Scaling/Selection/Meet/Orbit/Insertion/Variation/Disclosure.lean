module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.MissingFormula

/-! The finite likelihood and its reciprocal are exact inverses once
the box contains the marked site. Multiplying the rapidly converging
reciprocal error by both likelihoods yields the disclosure error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

open Reading.Orbit renaming weight → stageWeight

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}

variable {e : Estimates hk} {f g : ℕ → regular hk}

private theorem mark_eq (e : Estimates hk) (S : Finset Site) (x : ↥S → A) (f : regular hk) :
    flag S x f = times f ⟨_,regular_word e S x⟩ := by
  have hu : (⟨_,regular_word e S x⟩ : regular hk) = flag S x ⟨_,regular_one e⟩ :=
    Subtype.ext (cut_one S x).symm
  rw [hu,multiply_cut,times_unit e]

theorem close_flag (he : Close f g) (e : Estimates hk) (S : Finset Site) (x : ↥S → A)
    (hf : Moderate f) : Close (fun n => flag S x (f n)) (fun n => flag S x (g n)) := by
  simp only [mark_eq e S x]
  exact he.product (.refl _) hf (Moderate.const _)

theorem disclosed_moderate (e : Estimates hk) (i : Site) :
    Moderate (fun n => disclosed e i (cubes.box n)) := by
  unfold disclosed
  refine Moderate.sum _ (fun x n => flag {i} x
    (restrictTest e ((cubes.box n).erase i) ⟨_,regular_word e {i} x⟩)) ?_
  intro x _
  simp only [mark_eq e]
  refine Moderate.product ?_ (Moderate.const _)
  intro p hp
  let v : regular hk := ⟨_,regular_word e {i} x⟩
  refine ⟨0,moment p v,moment_nonneg ..,.of_forall fun n => ?_⟩
  rw [stageWeight,pow_zero,mul_one]
  exact local_lp hk _ p (by omega) (regular_moment v p)

theorem close_adjust {ι : Type*} {w : ℕ → Density ι e}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (h : ∀ d f, Close (fun n => read (w n) (cubes.box n) f d) (fun _ => T d f))
    (i : Site) (f : regular hk) (d : ι →₀ ℕ) :
    Close (fun n => adjust e i (w n) (cubes.box n) f d) (fun _ => adjusted e i T f d) := by
  unfold adjust adjusted
  refine Close.sum _ (fun x n => flag {i} x (read (w n) (cubes.box n)
    (times (undoLetter e i x) f) d)) (fun x _ => flag {i} x (T d (times (undoLetter e i x) f))) ?_
  intro x _
  have hl := h d (times (undoLetter e i x) f)
  exact close_flag hl e _ _ (hl.moderate (Moderate.const _))

theorem disclosure (he : Screen e) (hh : Homogeneous q) (i : Site) :
    Close (fun n => disclosed e i (cubes.box n)) (fun _ => uncovered e i) := by
  obtain ⟨T,_,hT⟩ := he.approaches hh (h := (0 : Row Unit hk)) rfl
  let one : regular hk := ⟨_,regular_one e⟩
  let F n := disclosed e i (cubes.box n)
  let G := uncovered e i
  let w := finiteWeights e (0 : Row Unit hk) rfl
  let R n := adjust e i (w n) (cubes.box n) one 0
  let R' := adjusted e i T one 0
  have hR : Close R (fun _ => R') := close_adjust hT i one 0
  obtain ⟨j,hj⟩ := cubes.cover {i}
  have hi (n : ℕ) (hn : j ≤ n) : times (F n) (R n) = one :=
    disclosed_adjust (w n) (singleton_subset_iff.mp (hj.trans (cubes.increase hn)))
  have hG : times G R' = one := by
    have hs := (disclosed_limit e i).product (strong_of_close hR (Strong.fixed _))
    refine (hs.congr (v := fun _ => one) ?_).unique (Strong.fixed one)
    filter_upwards [eventually_ge_atTop j] with n hn using hi n hn
  have hm := (disclosed_moderate e i).product (Moderate.const G)
  have h := (Close.refl _).product hR.symm hm (Moderate.const R')
  intro p hp d
  refine (h p hp d).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  simp only [Pi.sub_apply,productSeq]
  change ‖stageWeight d n * moment p (F n - G)‖ ≤
    stageWeight d n * moment p (times (times (F n) G) R' - times (times (F n) G) (R n))
  rw [times_assoc,hG,times_unit e,times_comm (F n) G,times_assoc,hi n hn,times_unit e]
  exact (Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (weight_one ..))
    (moment_nonneg ..))).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
