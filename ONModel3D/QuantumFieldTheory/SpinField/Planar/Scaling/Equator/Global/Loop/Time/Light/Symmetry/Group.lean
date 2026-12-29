module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Definition
public import UniqueCFT.Conformal.Spectrum.Horizontal
public import UniqueCFT.Entropy.WordTransport

/-! # The group fixing the magnetic image and every open local algebra -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic Apart)
open UniqueCFT.Geometry.Wedge (conjugate_inv conjugate_mul conjugate_one mem_conjugate)
open Set

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Properties of the time-zero plane used in extracting the symmetries. -/
structure Ambient (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop where
  norm : ‖Ω‖ = 1
  generated : Generated M
  localize : ∀ {C D : Set ℂ}, IsOpen D → Disjoint C D → Apart (M C) (M D)
  cyclic : ∀ C : Set ℂ, IsOpen C → C.Nonempty → Cyclic (M C) Ω
  spatial : Spatial M
  scalar : ∀ A ∈ (M Set.univ).commutant, ∃ c : ℂ, A = c • (1 : H →L[ℂ] H)

/-- Local symmetries fixing every magnetic vector. We use this description
to check that translations normalize the group. -/
def stabilizer (M : Set ℂ → VonNeumannAlgebra H) (j : E →ₗᵢ[ℂ] H) :
    Subgroup (Motion H) where
  carrier := {u | (∀ x ∈ Set.range j, u x = x) ∧ ∀ C, IsOpen C → conjugate u (M C) = M C}
  one_mem' := ⟨fun _ _ => rfl, fun C _ => conjugate_one (M C)⟩
  mul_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    refine ⟨fun x hx => ?_, fun C ho => ?_⟩
    · change u (v x) = x
      rw [hv _ hx,hu _ hx]
    · rw [conjugate_mul,hv' C ho,hu' C ho]
  inv_mem' := by
    rintro u ⟨hu,hu'⟩
    refine ⟨fun x hx => ?_, fun C ho => ?_⟩
    · exact (u.symm_apply_eq.mpr (hu _ hx).symm)
    · simpa only [hu' C ho] using conjugate_inv u (M C)

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H}
    {D : VonNeumannAlgebra H} {u : Motion H}

theorem mem_stabilizer :
    u ∈ stabilizer M j ↔
      (∀ x ∈ Set.range j, u x = x) ∧ ∀ C, IsOpen C → conjugate u (M C) = M C :=
  Iff.rfl

theorem Ambient.separating (h : Ambient Ω M) {C : Set ℂ} (ho : IsOpen C)
    (hb : Bornology.IsBounded C) {X Y : H →L[ℂ] H}
    (hx : X ∈ M C) (hy : Y ∈ M C) (he : X Ω = Y Ω) : X = Y := by
  have hd : Cyclic (M C).commutant Ω :=
    (h.cyclic (closure C)ᶜ isClosed_closure.isOpen_compl
      (nonempty_compl.mpr hb.isCompact_closure.ne_univ)).mono
      (h.localize ho (disjoint_compl_left.mono_right subset_closure))
  exact hd.ext (by rwa [VonNeumannAlgebra.commutant_commutant])
    (by rwa [VonNeumannAlgebra.commutant_commutant]) (fun _ _ => by rw [he])

theorem Magnetic.vacuum (m : Magnetic Ω M j D) : Ω ∈ Set.range j := by
  rw [← m.span]
  exact subset_closure ⟨1,rfl⟩

theorem Magnetic.fixed (m : Magnetic Ω M j D) (hu : u ∈ stabilizer M j) : u Ω = Ω :=
  (mem_stabilizer.mp hu).1 _ m.vacuum

theorem Magnetic.mem (m : Magnetic Ω M j D) (h : Ambient Ω M) (hu : u ∈ stabilizer M j) :
    u.toLinearIsometry.toContinuousLinearMap ∈ D := by
  rw [← m.masa]
  apply m.localize
  intro C ho hb A hA had
  have hΩ := m.fixed hu
  have ha : A Ω ∈ Set.range j := by
    rw [← m.span]
    exact subset_closure ⟨⟨A,had⟩,rfl⟩
  have hh : u.conjStarAlgEquiv A ∈ M C := by
    rw [← (mem_stabilizer.mp hu).2 C ho]
    exact mem_conjugate.mpr ((u.conjStarAlgEquiv.symm_apply_apply A).symm ▸ hA)
  have eq : u.conjStarAlgEquiv A = A := by
    apply h.separating ho hb hh hA
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show u.symm Ω = Ω from u.symm_apply_eq.mpr hΩ.symm]
    exact (mem_stabilizer.mp hu).1 _ ha
  refine ContinuousLinearMap.ext fun x => ?_
  change u (A x) = A (u x)
  have he := DFunLike.congr_fun eq (u x)
  rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, u.symm_apply_apply] at he

theorem Magnetic.commutes (m : Magnetic Ω M j D) (h : Ambient Ω M)
    (u v : stabilizer M j) : Commute u.val v.val := by
  have hv := m.mem h v.property
  rw [← m.masa] at hv
  have he := VonNeumannAlgebra.mem_commutant_iff.mp hv _ (m.mem h u.property)
  exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun he x

theorem Magnetic.of_unitary (m : Magnetic Ω M j D)
    (hu : u.toLinearIsometry.toContinuousLinearMap ∈ D) (hΩ : u Ω = Ω) :
    ∀ x ∈ Set.range j, u x = x := by
  rw [← m.span]
  change closure _ ⊆ {x | u x = x}
  refine closure_minimal ?_ (isClosed_eq u.continuous continuous_id)
  rintro _ ⟨A,rfl⟩
  rw [← m.masa] at hu
  have he := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hu _ A.property) Ω
  change A.val (u Ω) = u (A.val Ω) at he
  rw [hΩ] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
