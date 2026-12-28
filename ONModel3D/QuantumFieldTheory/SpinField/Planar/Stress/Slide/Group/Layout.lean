module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Disjoint

/-!
# Four transverse arms in arbitrary order

The pending set records which transverse arms still have their original
heights. Every motion preserves both horizontal coordinates and hence
all remaining horizontal cuts. The two vertical arms keep their heights.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group

open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def bottom : Arm := (2,false)

def transverse : Finset Arm := Finset.univ.filter fun a => a.1 ≠ 2

@[simp] theorem mem_transverse (a : Arm) : a ∈ transverse ↔ a.1 ≠ 2 := by
  simp [transverse]

def level (n d : ℕ) : ℤ := (↑(n / 2) : ℤ) + 1 + 3*d

structure Range (n d : ℕ) : Prop where
  pos : 1 ≤ d
  small : 16 * d ≤ n

/-- The horizontal cuts, the vertical bounds for pending and completed
arms, and the unshifted negative vertical arm. -/
structure Layout (n d : ℕ) (S : Finset Arm) (B : Arm → Block) : Prop where
  size : Range n d
  spaced : Spaced n d B
  horizontal : ∀ b, ∀ x ∈ (B b).sites, ∀ j : Fin 3, j ≠ 2 → |x j| ≤ (n : ℤ)
  near : ∀ a : Arm, a.1 ≠ 2 → ∀ b, b ≠ a → ∀ x ∈ (B b).sites,
    coord a x ≤ level n d - 2*d
  far : ∀ a : Arm, a.1 ≠ 2 → ∀ x ∈ (B a).sites, level n d + 2*d ≤ coord a x
  low : ∀ x ∈ (B bottom).sites, |x 2| ≤ (n : ℤ) ∧ level n d + 2*d ≤ coord bottom x
  pending : ∀ a ∈ S, ∀ x ∈ (B a).sites, |x 2| ≤ (n : ℤ)
  high : ∀ b, b ∉ S → b ≠ bottom → ∀ x ∈ (B b).sites, (↑(n / 2) : ℤ) ≤ x 2

variable {n d t : ℕ} {a b : Arm} {S : Finset Arm} {B : Arm → Block}

theorem Range.center (_H : Range n d) : (↑(n / 4) : ℤ) + 2*d ≤ level n d := by
  unfold level
  omega

theorem Range.edge (H : Range n d) : level n d + d ≤ 8 * (n : ℤ) := by
  have := H.pos
  have := H.small
  unfold level
  omega

theorem Layout.split (H : Layout n d S B) (ha : a.1 ≠ 2) :
    Split n d a a (level n d) B :=
  ⟨H.spaced,H.size.center,H.size.edge,H.near a ha,H.far a ha⟩

theorem Layout.advance (H : Layout n d (insert a S) B) (ha : a.1 ≠ 2)
    (has : a ∉ S) (ht : 10*n ≤ t ∧ t ≤ 11*n) :
    Layout n d S (slide B a 2 t) := by
  have hbot : bottom ≠ a := fun he => ha (congrArg Prod.fst he.symm)
  have hpend := H.pending a (Finset.mem_insert_self _ _)
  refine ⟨H.size,(H.split ha).slide_spaced ha hpend ht,?_,?_,?_,?_,?_,?_⟩
  · intro b x hx j hj
    by_cases hb : b = a
    · subst b
      obtain ⟨y,hy,rfl⟩ := slide_site hx
      rw [Pi.add_apply,Pi.single_eq_of_ne hj,zero_add]
      exact H.horizontal a y hy j hj
    exact H.horizontal b x (slide_rest hb hx) j hj
  · intro e he b hb x hx
    by_cases h : b = a
    · subst b
      obtain ⟨y,hy,rfl⟩ := slide_site hx
      rw [coord_add e he]
      exact H.near e he a hb y hy
    exact H.near e he b hb x (slide_rest h hx)
  · intro b hb x hx
    by_cases h : b = a
    · subst b
      obtain ⟨y,hy,rfl⟩ := slide_site hx
      rw [coord_add a ha]
      exact H.far a ha y hy
    exact H.far b hb x (slide_rest h hx)
  · exact fun x hx => H.low x (slide_rest hbot hx)
  · intro b hb x hx
    have h : b ≠ a := by rintro rfl; contradiction
    exact H.pending b (Finset.mem_insert_of_mem hb) x (slide_rest h hx)
  · intro b hb hbot x hx
    by_cases h : b = a
    · subst b
      obtain ⟨y,hy,rfl⟩ := slide_site hx
      have := abs_le.mp (hpend y hy)
      rw [Pi.add_apply,Pi.single_eq_same]
      omega
    exact H.high b (by simpa [h] using hb) hbot x (slide_rest h hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group
end
