module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Missing.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Missing.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Deleted

/-! Use the exact connected Bayes identity at each finite volume.
On a moving site the marked inputs are stable by the two-shell
comparison in the full window. The triangular recurrence therefore
propagates stability to the punctured window. -/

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

open Restart.Layer (shiftMap)
variable [DecidableEq ι] {i : Site} {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

def omitted (e : Estimates hk) (hh : Homogeneous q) (h₀ : h 0 = 0) (i : Site)
    (f v : regular hk) (d : ι →₀ ℕ) (n : ℕ) (x : Site) :=
  if x ∈ box (combine n r) then covariance
    (evaluation (finiteWeights e h h₀ n) (puncture i n)) f (shiftMap hk hh x v) d
  else 0

theorem missing_stable (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) (puncture i) T) (f v : regular hk)
    (d : ι →₀ ℕ) :
    Stable (omitted e hh h₀ i f v d) := by
  obtain ⟨U,hU,_⟩ := he.approaches hh h₀
  let w := finiteWeights e h h₀
  let one : regular hk := ⟨_,regular_one e⟩
  let B (z : regular hk) (n : ℕ) (x : Site) (a : ι →₀ ℕ) :=
    if x ∈ box (combine n r) then marked (w n) i (cubes.box n) z (shiftMap hk hh x v) a
    else 0
  have hb (z : regular hk) (a : ι →₀ ℕ) : Stable (fun n x => B z n x a) :=
    stable_marked he hh h₀ i z v a
  have hd := Stable.fixed (disclosure he hh i)
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have hv := Stable.convolve (u := fun n _ => read (w n) (puncture i n) f) (v := B one)
      (fun a => Stable.fixed (deleted_close he hh hT f a)) (hb one) d
    have hs := Stable.sum (earlier d)
      (fun a n x => times (adjust e i (w n) (cubes.box n) one a.1)
        (omitted e hh h₀ i f v a.2 n x))
      (fun a ha => (Stable.fixed (adjusted_close he hh hU i one a.1)).product
        (ih _ (earlier_mem ha).2))
    refine (hd.product (((hb f d).sub hv).sub hs)).congr ?_
    obtain ⟨m,hm⟩ := cubes.cover {i}
    filter_upwards [eventually_ge_atTop m] with n hn x
    have hi : i ∈ cubes.box n := singleton_subset_iff.mp (hm.trans (cubes.increase hn))
    by_cases hx : x ∈ box (combine n r)
    · simp only [B,omitted,ite_eq_left hx,puncture,convolve]
      exact (missing_recursion (w n) hi f (shiftMap hk hh x v) d).symm
    have hz (u : regular hk) : times u 0 = 0 := map_zero (multiply u)
    simp [B,omitted,hx,convolve,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
