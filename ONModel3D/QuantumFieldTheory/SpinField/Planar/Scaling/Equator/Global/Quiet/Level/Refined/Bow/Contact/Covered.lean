module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Sheet

/-! Connect the finite lists of supporting circles to the
actual region boundaries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Metric Set Real
open Latitude (widths)
open Bow.Fan (Chart Data post size offset)
open scoped Classical

variable {θ d r b u w : ℝ} {K : ListOfCircles} {g : Chart} {n : ℕ} {X Y : Set ℂ}

def Covered (K : ListOfCircles) (X : Set ℂ) := frontier X ⊆ carrier K

theorem Covered.union (a : Covered K X) (b : Covered K Y) : Covered K (X ∪ Y) :=
  (frontier_union_subset ..).trans (union_subset
    (inter_subset_left.trans a) (inter_subset_right.trans b))

theorem Covered.inter (a : Covered K X) (b : Covered K Y) : Covered K (X ∩ Y) :=
  (frontier_inter_subset ..).trans (union_subset
    (inter_subset_left.trans a) (inter_subset_right.trans b))

theorem Covered.insert (a : Covered K X) (i : Mark) : Covered (insert i K) X := by
  intro x hx
  obtain ⟨j,hj,hh⟩ := mem_iUnion₂.mp (a hx)
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem hj,hh⟩

theorem Covered.disk (he : reference g r ∈ K) : Covered K (g.disk r) :=
  frontier_ball_subset_sphere.trans (cover he)

theorem Covered.cap (h : Data θ d r) (he : capMark θ d r b ∈ K) :
    Covered K (Bow.cap (θ,r) d b) := by
  rw [h.disk]
  exact frontier_ball_subset_sphere.trans (cover he)

theorem basic (h : Data θ d r) (b u : ℝ) :
    let K := base θ d r b u
    Covered K (cap (θ,r) d (b-u)) ∧ Covered K (cap (θ,r) d b) ∧
      Covered K (cap (θ,r) d (b+u)) :=
  ⟨Covered.cap h (by simp [base]),Covered.cap h (by simp [base]),Covered.cap h (by simp [base])⟩

theorem Covered.shell (h : Covered (base θ d r b u) X) :
    Covered (Contact.shell θ d r b u) X :=
  (h.insert _).insert _

theorem polar_support (θ d r b u : ℝ) :
    Fan.ringSet θ d r ⊆ carrier (shell θ d r b u) :=
  union_subset (cover (show ((0:ℂ),Fan.size θ d r+offset θ d r) ∈ shell θ d r b u by simp [shell,large,small]))
    (cover (show ((0:ℂ),Fan.size θ d r-offset θ d r) ∈ shell θ d r b u by simp [shell,large,small]))

theorem ends_support (θ d r b u : ℝ) :
    Fan.support θ d r (b-u) b ⊆ carrier (shell θ d r b u) ∧
    Fan.support θ d r b (b+u) ⊆ carrier (shell θ d r b u) := by
  have h₁ := cover (show (post θ d (b-u) r,Fan.size θ d r) ∈ shell θ d r b u by
    change capMark θ d r (b-u) ∈ _
    simp [shell,base])
  have h₂ := cover (show (post θ d b r,Fan.size θ d r) ∈ shell θ d r b u by
    change capMark θ d r b ∈ _
    simp [shell,base])
  have h₃ := cover (show (post θ d (b+u) r,Fan.size θ d r) ∈ shell θ d r b u by
    change capMark θ d r (b+u) ∈ _
    simp [shell,base])
  exact ⟨union_subset (union_subset h₁ h₂) (polar_support ..),
    union_subset (union_subset h₂ h₃) (polar_support ..)⟩

theorem complete_rim (he : Basis w n (insert (reference g r) K)) (hn : n ≤ 12)
    (hx : Covered K X) (hy : Covered K Y) : Fan.RimSet w X Y (g.disk r) :=
  he.rim hn (hx.insert _) (hy.insert _) (Covered.disk (Finset.mem_insert_self ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
