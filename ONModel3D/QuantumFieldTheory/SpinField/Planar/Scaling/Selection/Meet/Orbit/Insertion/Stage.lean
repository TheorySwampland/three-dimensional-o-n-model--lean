module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Deletion

/-! Compare adjacent volumes with optional exterior perturbations.
The perturbations may use different finite support boxes at every
coefficient. The inner part of a deletion is common to both stages. -/

@[expose] public section
noncomputable section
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

structure Stage (ι : Type*) (hk : K.push q = q) where
  level : ℕ → ℕ
  range : ∀ n, n ≤ level n ∧ level n ≤ n+1
  extra : Potential ι hk
  zero : ∀ n, extra n 0 = 0
  bound : ∀ d, Moderate (fun n => extra n d)
  outside : ∀ d, ∀ᶠ n in atTop, ∃ N : ℕ,
    Supported (box N \ box (combine n r / 2)) (extra n d)

def Early (i : Fin (k+1)) : Prop := 2*(6*i.val+5)+1 ≤ 8*(k+1)+8

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Early.half (hi : Early i) (r : ℕ) {n : ℕ} (hn : 0 < n) :
    combine (far i n) r ≤ combine n r / 2 := by
  have ht : (8*(k+1)+8) * Geometry.scale k n ≤ n := Nat.mul_div_le n _
  have hu := (Nat.mul_le_mul_right (Geometry.scale k n) hi).trans ht
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at hu
  have hm : 2 * far i n + 1 ≤ n := by
    unfold far
    by_cases h : Geometry.scale k n = 0
    · simpa [h] using (show 1 ≤ n from hn)
    omega
  have hv := Nat.mul_le_mul_right (width r) hm
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at hv
  unfold combine
  have : r ≤ width r := by unfold width; omega
  omega

def common (h : Row ι hk) (R : Finset (Fin (k+1))) (i : Fin (k+1)) : Potential ι hk :=
  fun n d => sumAt hk (Geometry.inner r n R i) (Geometry.scale k n) (h d)

def center (hk : K.push q = q) (k : ℕ) (f : regular hk) (n : ℕ) :=
  crop hk (Geometry.scale k n) f

theorem common_zero (h₀ : h 0 = 0) (R : Finset (Fin (k+1))) (i : Fin (k+1)) (n : ℕ) :
    common h R i n 0 = 0 := by rw [common,h₀,sumAt_zero]

theorem common_support (h : Row ι hk) (R : Finset (Fin (k+1))) (i : Fin (k+1))
    (n : ℕ) (d : ι →₀ ℕ) :
    Supported (innerBox r i n) (common h R i n d) :=
  sumAt_supported hk _ fun _ hu _ hj => Geometry.inside hj hu

theorem center_close (hk : K.push q = q) (k : ℕ) (f : regular hk) :
    Close (center hk k f) (fun _ => f) := by
  obtain ⟨D,hD⟩ := Geometry.positive k
  exact crop_close hk f (.of_forall hD)

theorem center_inside (hk : K.push q = q) (i : Fin (k+1)) (f : regular hk) :
    Inside (innerBox r i) (center hk k f) :=
  .of_forall fun n => (crop_supported hk _ _).mono (Critical.Cut.box_subset
    ((ordered i n).1.trans (Tree.le_combine _ _)))

namespace Stage

variable (s : Stage ι hk)

def window (s : Stage ι hk) (n : ℕ) := cubes.box (s.level n)

def masked (s : Stage ι hk) (h : Row ι hk) (R : Finset (Fin (k+1))) : Potential ι hk :=
  fun n d => s.extra n d + sumAt hk (sites r n (s.level n) R) (Geometry.scale k n) (h d)

def exterior (s : Stage ι hk) (h : Row ι hk) (R : Finset (Fin (k+1))) (i : Fin (k+1)) :
    Potential ι hk :=
  fun n d => s.extra n d + sumAt hk (outer r n (s.level n) R i) (Geometry.scale k n) (h d)

theorem masked_zero (h₀ : h 0 = 0) (R : Finset (Fin (k+1))) (n : ℕ) :
    s.masked h R n 0 = 0 := by rw [masked,s.zero,h₀,sumAt_zero,add_zero]

theorem exterior_zero (h₀ : h 0 = 0) (R : Finset (Fin (k+1))) (i : Fin (k+1)) (n : ℕ) :
    s.exterior h R i n 0 = 0 := by rw [exterior,s.zero,h₀,sumAt_zero,add_zero]

theorem split (h : Row ι hk) (R : Finset (Fin (k+1))) (i : Fin (k+1)) (n : ℕ) :
    s.masked h R n = s.exterior h R i n + common h R i n := by
  funext d
  rw [masked,Pi.add_apply,exterior,common,sumAt_add hk (contained r R i (s.range n).1),add_assoc]
  rfl

theorem fits (i : Fin (k+1)) : Fits i s.window := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hl := (s.range n).1
  refine ⟨s.level n - 1,?_,(before i _ hn).trans (Nat.sub_le_sub_right hl _)⟩
  unfold window
  generalize s.level n = a at *
  cases a with
  | zero => omega
  | succ _ => rfl

theorem degree [DecidableEq ι] (e : Estimates hk) (h₀ : h 0 = 0) (k : ℕ) (f : regular hk)
    (d : ι →₀ ℕ) (n : ℕ) :
    Degree d.degree (fun R : Finset (Fin (k+1)) =>
      read (exponential e (s.masked h R) (s.masked_zero h₀ R) n) (s.window n) f d) := by
  refine read_degree _ (entry_degree e (fun R => s.masked h R n)
    (fun R => s.masked_zero h₀ R n) ?_) _ _ _
  intro a
  by_cases ha : a = 0
  · subst a
    simp_rw [s.masked_zero h₀]
    exact Degree.const _ _
  exact (Degree.const a.degree (s.extra n a)).add
    (mask_degree hk n (s.level n) _ (h a)
      (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff a).mp ha)))

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
