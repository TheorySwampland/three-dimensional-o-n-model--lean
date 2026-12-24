module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Bend
public import ONModel3D.StatisticalMechanics.FixedCenter.Swap

/-! Two-block splittings of the spins with three and four components for every
choice of two coordinate axes. The axes are moved by permutations of the
coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.OrderedPhase.Radial

variable {N : ℕ+} {A : Finset (Fin N)} {i k : Fin N}


/-- The spin whose coordinate `c` is the coordinate `π c` of the given one. -/
def relabel (π : Equiv.Perm (Fin N)) : Spin N ≃ₜ Spin N :=
  rotateSpin (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π.symm)

theorem relabel_apply (π : Equiv.Perm (Fin N)) (s : Spin N) (c : Fin N) :
    (relabel π s).val c = s.val (π c) := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π.symm s.val) c = _
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

theorem relabel_preserving (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (relabel π) (sphereLaw N) (sphereLaw N) := rotateSpin_measurePreserving _

/-- A splitting read after a permutation of the coordinates. -/
def permute (D : Split A i k) (π : Equiv.Perm (Fin N)) :
    Split (A.map π.toEmbedding) (π i) (π k) where
  P := D.P
  Q := D.Q
  prior := D.prior
  coord := D.coord ∘ relabel π
  cont := D.cont.comp (relabel π).continuous
  left s t := by
    refine (D.left _ _).trans ?_
    simp only [proj, relabel_apply, Finset.sum_map, Equiv.coe_toEmbedding]
  right s t := by
    refine (D.right _ _).trans ?_
    have he : (A.map π.toEmbedding)ᶜ = Aᶜ.map π.toEmbedding := by
      ext c
      simp only [Finset.mem_compl, Finset.mem_map_equiv]
    rw [he]
    simp only [proj, relabel_apply, Finset.sum_map, Equiv.coe_toEmbedding]
  fst s := (D.fst _).trans (relabel_apply π s i)
  snd s := (D.snd _).trans (relabel_apply π s k)
  law := by
    rw [← Measure.map_map D.cont.measurable (relabel π).continuous.measurable,
      (relabel_preserving π).map_eq]
    exact D.law

/-- The first block carries the plane of the axes `i` and `j`. -/
def IsPlanar (D : Split A i k) (j : Fin N) : Prop :=
  Bends D.P ∧ ∀ s, (D.coord s).1 = (s.val i, s.val j)

theorem IsPlanar.permute {D : Split A i k} {j : Fin N} (h : IsPlanar D j)
    (π : Equiv.Perm (Fin N)) : IsPlanar (permute D π) (π j) := by
  refine ⟨h.1, fun s => (h.2 _).trans ?_⟩
  rw [relabel_apply, relabel_apply]

/-- With three or four components every coordinate plane is the first block of a splitting. -/
theorem exists_planar (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) {i j : Fin N} (hij : i ≠ j) :
    ∃ (A : Finset (Fin N)) (k : Fin N) (D : Split A i k), IsPlanar D j := by
  have hN : N = 3 ∨ N = 4 := by
    rcases (show N.val = 3 ∨ N.val = 4 by omega) with h | h
    · exact .inl (PNat.eq h)
    · exact .inr (PNat.eq h)
  rcases hN with rfl | rfl
  · have hd : IsPlanar (FixedCenter.swap splitThree) 2 := ⟨bends_rotors, fun s => rfl⟩
    obtain ⟨π, h1, h2⟩ : ∃ π : Equiv.Perm (Fin (3 : ℕ+)), π 1 = i ∧ π 2 = j := by
      revert i j
      decide
    subst h1 h2
    exact ⟨_, _, _, hd.permute π⟩
  · have hd : IsPlanar splitFour 2 := ⟨bends_rotors, fun s => rfl⟩
    obtain ⟨π, h1, h2⟩ : ∃ π : Equiv.Perm (Fin (4 : ℕ+)), π 0 = i ∧ π 2 = j := by
      revert i j
      decide
    subst h1 h2
    exact ⟨_, _, _, hd.permute π⟩

private theorem mem_moved {π : Equiv.Perm (Fin N)} {A : Finset (Fin N)} {c : Fin N} :
    π c ∈ A.map π.toEmbedding ↔ c ∈ A := Finset.mem_map' _

/-- With two to four components two axes can be placed in different blocks. -/
theorem exists_separating (h2 : 2 ≤ N.val) (h4 : N.val ≤ 4) {i j : Fin N} (hij : i ≠ j) :
    ∃ A : Finset (Fin N), i ∈ A ∧ j ∉ A ∧ Nonempty (Split A i j) := by
  have hN : N = 2 ∨ N = 3 ∨ N = 4 := by
    rcases (show N.val = 2 ∨ N.val = 3 ∨ N.val = 4 by omega) with h | h | h
    · exact .inl (PNat.eq h)
    · exact .inr (.inl (PNat.eq h))
    · exact .inr (.inr (PNat.eq h))
  rcases hN with rfl | rfl | rfl
  · obtain ⟨π, h1, h2⟩ : ∃ π : Equiv.Perm (Fin (2 : ℕ+)), π 0 = i ∧ π 1 = j := by
      revert i j
      decide
    subst h1 h2
    exact ⟨_, mem_moved.mpr (by decide), mem_moved.not.mpr (by decide), ⟨permute splitTwo π⟩⟩
  · obtain ⟨π, h1, h2⟩ : ∃ π : Equiv.Perm (Fin (3 : ℕ+)), π 0 = i ∧ π 1 = j := by
      revert i j
      decide
    subst h1 h2
    exact ⟨_, mem_moved.mpr (by decide), mem_moved.not.mpr (by decide), ⟨permute splitThree π⟩⟩
  · obtain ⟨π, h1, h2⟩ : ∃ π : Equiv.Perm (Fin (4 : ℕ+)), π 0 = i ∧ π 1 = j := by
      revert i j
      decide
    subst h1 h2
    exact ⟨_, mem_moved.mpr (by decide), mem_moved.not.mpr (by decide), ⟨permute splitFour π⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
