module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Missing.Change

/-! Pointwise convergence on the punctured window and reconstruction
of the punctured potential from its finite spatial reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

open Restart.Layer (shiftMap potential_moderate potential_close region)

variable [DecidableEq ι] {i : Site} {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem omitted_supported (e : Estimates hk) (hh : Homogeneous q) (h₀ : h 0 = 0) (i : Site)
    (f v : regular hk) (d : ι →₀ ℕ) (n : ℕ) (x : Site) :
    Supported (cubes.box n) (omitted e hh h₀ i f v d n x) := by
  unfold omitted
  split
  · exact (bracket_supported ..).mono (erase_subset i (cubes.box n))
  exact Supported.zero _ _

private theorem deleted_bracket (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) (puncture i) T) (f g : regular hk) (d : ι →₀ ℕ) :
    Close (bracket (finiteWeights e h h₀) (puncture i) (fun _ => f) (fun _ => g) d)
      (fun _ => covariance T f g d) := by
  have hc (v : regular hk) := deleted_close he hh hT v
  have hm (v : regular hk) (a : ι →₀ ℕ) := (hc v a).moderate (Moderate.const _)
  let w := finiteWeights e h h₀
  exact (hc (times f g) d).sub (Close.sum (antidiagonal d)
    (fun a => productSeq (response w (puncture i) (fun _ => f) a.1)
      (response w (puncture i) (fun _ => g) a.2))
    (fun a => productSeq (fun _ => T a.1 f) (fun _ => T a.2 g))
    (fun a _ => (hc f _).product (hc g _) (hm f _) (hm g _)))

theorem omitted_limit (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) (puncture i) T)
    (f v : regular hk) (d : ι →₀ ℕ) (x : Site) :
    Tendsto (fun n => (omitted e hh h₀ i f v d n x).val) atTop
      (𝓝 (covariance T f (shiftMap hk hh x v) d).val) := by
  have ht := (deleted_bracket he hh hT f (shiftMap hk hh x v) d).tends
  have hb := ht.add (tendsto_const_nhds (x := (covariance T f (shiftMap hk hh x v) d).val))
  simp only [sub_add_cancel,zero_add] at hb
  refine hb.congr' ?_
  obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx := Critical.mem_box_norm.mpr (hN.trans (Nat.cast_le.mpr (hn.trans (Tree.le_combine n r))))
  rw [omitted,ite_eq_left hx]
  rfl

theorem omitted_sum (e : Estimates hk) (hh : Homogeneous q) (h₀ : h 0 = 0) (i : Site)
    (f v : regular hk) (d : ι →₀ ℕ) :
    Close (fun n => covariance (evaluation (finiteWeights e h h₀ n) (puncture i n))
      f (potential hk n v) d)
      (fun n => ∑ x ∈ box (combine n r), omitted e hh h₀ i f v d n x) := by
  have hm : RowBound (finiteWeights e h h₀) := finite_moderate hh e h₀
  have hb := bracket_close (puncture i) hm (Moderate.const f) (potential_moderate hk hh v)
    (w' := finiteWeights e h h₀) (fun _ => Close.refl _) (Close.refl _)
    (potential_close hk hh v) d
  have hu (n : ℕ) :
      (∑ x ∈ box (combine n r), omitted e hh h₀ i f v d n x) =
      covariance (evaluation (finiteWeights e h h₀ n) (puncture i n)) f
        (region hk hh v (combine n r)) d := by
    rw [region,covariance_sum]
    exact sum_congr rfl fun x hx => by rw [omitted,ite_eq_left hx]
  simp_rw [hu]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
