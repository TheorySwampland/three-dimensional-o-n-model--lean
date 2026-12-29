module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Agreement

/-! Remove the common input and potential cutoffs. The short layers
were chosen on the same scale as the empty shells. Their discarded
parts are summable with every polynomial weight. -/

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
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

namespace Stage

variable (s : Stage ι hk)

def full (s : Stage ι hk) (h : Row ι hk) : Potential ι hk :=
  fun n d => s.extra n d + potential hk (s.level n) (h d)

theorem full_zero (h₀ : h 0 = 0) (n : ℕ) : s.full h n 0 = 0 := by
  rw [full,s.zero,h₀,potential_zero,add_zero]

theorem full_box (n : ℕ) : box (combine (s.level n) r) ⊆ box (combine (n+1) r) :=
  Critical.Cut.box_subset (Nat.add_le_add_right (Nat.mul_le_mul_right _ (s.range n).2) _)

theorem full_bound (hh : Homogeneous q) (h : Row ι hk) (d : ι →₀ ℕ) :
    Moderate (fun n => s.full h n d) :=
  (s.bound d).add (sumAt_moderate hk hh (h d) (r := s.level) (.of_forall s.full_box))

theorem trim (hh : Homogeneous q) (h : Row ι hk) (k : ℕ) (d : ι →₀ ℕ) :
    Close (fun n => s.full h n d)
      (fun n => s.masked h (∅ : Finset (Fin (k+1))) n d) := by
  obtain ⟨D,hD⟩ := Geometry.positive k
  have hl (n : ℕ) : Geometry.scale k n ≤ s.level n :=
    (Nat.div_le_self ..).trans (s.range n).1
  simp only [masked,Geometry.empty]
  exact (Close.refl (fun n => s.extra n d)).add
    (sumAt_close hk hh (h d) (.of_forall s.full_box) (.of_forall hl) (.of_forall hD))

variable [DecidableEq ι]

theorem trim_read (e : Estimates hk) (hh : Homogeneous q) (h₀ : h 0 = 0) (k : ℕ)
    (f : regular hk) (d : ι →₀ ℕ) :
    let R : Finset (Fin (k+1)) := ∅
    Close (response (exponential e (s.full h) (s.full_zero h₀)) s.window (fun _ => f) d)
      (response (exponential e (s.masked h R) (s.masked_zero h₀ R)) s.window
        (center hk k f) d) := by
  intro R
  have hm := s.full_bound hh h
  exact close_response s.window (moderate_entry e (s.full_zero h₀) hm) (Moderate.const f)
    (close_entry e (s.full_zero h₀) (s.masked_zero h₀ R) hm (s.trim hh h k))
    (center_close hk k f).symm d

theorem compare (t : Stage ι hk) (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (f : regular hk) (d : ι →₀ ℕ) :
    Close (response (exponential e (s.full h) (s.full_zero h₀)) s.window (fun _ => f) d)
      (response (exponential e (t.full h) (t.full_zero h₀)) t.window (fun _ => f) d) :=
  (s.trim_read e hh h₀ (2*d.degree+1) f d).trans
    ((s.agreement t he hh h₀ f d).trans (t.trim_read e hh h₀ _ f d).symm)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
