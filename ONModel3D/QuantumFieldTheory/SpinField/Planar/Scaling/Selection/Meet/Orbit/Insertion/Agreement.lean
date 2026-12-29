module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Restore

/-! On a nonempty deletion the guarded response can be read at
a common inner window. The alternating identity removes the guard
without changing rapid agreement of the two stages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Insertion.Geometry (near far sites outer ordered positive before contained)

variable {ι : Type*} {i : Fin (k+1)} {h : Row ι hk}

open Restart.Layer

variable {R : Finset (Fin (k+1))}

namespace Stage

variable (s : Stage ι hk)

theorem subset (R : Finset (Fin (k+1))) (n : ℕ) :
    sites r n (s.level n) R ⊆ box (combine (n+1) r) := by
  exact (Geometry.subset ..).trans (Critical.Cut.box_subset
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (s.range n).2) _))

theorem common_bound (hh : Homogeneous q) (h : Row ι hk) (R : Finset (Fin (k+1)))
    (i : Fin (k+1)) (d : ι →₀ ℕ) : Moderate (fun n => common h R i n d) :=
  sumAt_moderate hk hh (h d)
    (.of_forall fun n => (contained r R i (Nat.le_succ n)).trans (Geometry.subset ..))

theorem exterior_bound (hh : Homogeneous q) (h : Row ι hk) (R : Finset (Fin (k+1)))
    (i : Fin (k+1)) (d : ι →₀ ℕ) : Moderate (fun n => s.exterior h R i n d) :=
  (s.bound d).add (sumAt_moderate hk hh (h d)
    (V := fun n => outer r n (s.level n) R i) (r := Geometry.scale k)
    (.of_forall fun n => Finset.sdiff_subset.trans (s.subset R n)))

theorem exterior_away (h : Row ι hk) (hi : i ∈ R) (hi' : Early i) (d : ι →₀ ℕ) :
    Away i (fun n => s.exterior h R i n d) := by
  refine Away.add (f := fun n => s.extra n d)
    (g := fun n => sumAt hk (outer r n (s.level n) R i) (Geometry.scale k n) (h d)) ?_ ?_
  · filter_upwards [s.outside d,eventually_gt_atTop 0] with n hn hn'
    obtain ⟨N,hN⟩ := hn
    exact ⟨N,hN.mono (sdiff_subset_sdiff (Finset.Subset.refl _)
      (Critical.Cut.box_subset (hi'.half r hn')))⟩
  exact .of_forall fun n => ⟨combine (2*n+2) r,sumAt_supported hk _ fun _ hx _ hj =>
    Geometry.outside hi (s.range n).2 hj hx⟩

variable [DecidableEq ι]

theorem guarded (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (hi : i ∈ R) (hi' : Early i) (f : regular hk) (d : ι →₀ ℕ) :
    Close (response (exponential e (s.masked h R) (s.masked_zero h₀ R)) s.window
      (center hk k f) d)
      (response (exponential e (common h R i) (common_zero h₀ R i))
        (middleBox i) (center hk k f) d) :=
  he.separate (s.fits i) (s.masked_zero h₀ R) (s.exterior_zero h₀ R i) (common_zero h₀ R i)
    (s.split h R i) (s.exterior_bound hh h R i) (common_bound hh h R i)
    (common_support h R i) (s.exterior_away h hi hi')
    ((center_close hk k f).moderate (Moderate.const f)) (center_inside hk i f) d

theorem agreement (t : Stage ι hk) (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (f : regular hk) (d : ι →₀ ℕ) :
    let k := 2*d.degree+1
    let R : Finset (Fin (k+1)) := ∅
    Close (response (exponential e (s.masked h R) (s.masked_zero h₀ R)) s.window
      (center hk k f) d)
      (response (exponential e (t.masked h R) (t.masked_zero h₀ R)) t.window
        (center hk k f) d) := by
  intro k _
  let a : Fin (d.degree+1) ↪ Fin (k+1) :=
    Fin.castLEEmb (by unfold k; omega)
  let U := univ.map a
  have hu : d.degree < U.card := by simp [U]
  let F (u : Stage ι hk) (V : Finset (Fin (k+1))) :=
    response (exponential e (u.masked h V) (u.masked_zero h₀ V)) u.window (center hk k f) d
  refine close_empty (f := F s) (g := F t) hu
    (fun n => s.degree e h₀ k (center hk k f n) d n)
    (fun n => t.degree e h₀ k (center hk k f n) d n) ?_
  rintro V hV ⟨i,hi⟩
  obtain ⟨j,_,rfl⟩ := mem_map.mp (hV hi)
  have hj : Early (a j) := by
    change 2*(6*j.val+5)+1 ≤ 8*(k+1)+8
    unfold k
    omega
  exact (s.guarded he hh h₀ hi hj f d).trans (t.guarded he hh h₀ hi hj f d).symm

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
