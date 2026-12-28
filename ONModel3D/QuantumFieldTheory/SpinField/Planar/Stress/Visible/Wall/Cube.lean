module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! # The complete cubic layer is a Markov separator -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {C : ℝ}

theorem good_weight (o : ↥Ω) (D : Finset LatticeBond) : Good (Tube.weight betaChi o D) :=
  ⟨continuous_graphWeight _ _ _,graphWeight_pos _ _ _⟩

theorem good_induced (o : ↥Ω) (S : Finset Site) : Good (induced betaChi o S) :=
  ⟨continuous_graphWeight _ _ _,graphWeight_pos _ _ _⟩

private theorem outside_support (hr : 1 ≤ r) (e : LatticeBond)
    (he : e ∈ internalBonds Ω \ internalBonds (box r)) :
    e.1 ∈ Ω \ box (r-1) ∧ target e ∈ Ω \ box (r-1) := by
  obtain ⟨hΩ,h⟩ := Finset.mem_sdiff.mp he
  obtain ⟨h₁,h₂⟩ := mem_internal.mp hΩ
  have hu := Angle.box_le_box (Nat.sub_le r 1)
  refine ⟨Finset.mem_sdiff.mpr ⟨h₁,fun hx => h ?_⟩,Finset.mem_sdiff.mpr ⟨h₂,fun hy => h ?_⟩⟩
  · have hp := (Pressure.step_mem_box_succ hx e.2).1
    rw [Nat.sub_add_cancel hr] at hp
    exact mem_internal.mpr ⟨hu hx,hp⟩
  · have hp := (Pressure.step_mem_box_succ hy e.2).2
    rw [Nat.sub_add_cancel hr,target,add_sub_cancel_right] at hp
    exact mem_internal.mpr ⟨hp,hu hy⟩

/-- After pinning one complete layer there is no free variable shared
between the two factors, including at corners of the cube. -/
theorem screens_cube (o : ↥Ω) (hr : 1 ≤ r) (hΩ : box r ⊆ Ω) :
    Screens (induced betaChi o Ω) (region Ω (cubeWall r))
      (region Ω (box r)) (region Ω (Ω \ box (r-1))) := by
  have h := XY.Current.internal_mono hΩ
  rw [← Tube.weight_internal]
  intro F G hf hg hF hG x
  refine screens_of_factor (S := region Ω (cubeWall r)) (good_weight o (internalBonds (box r)))
    (good_weight o (internalBonds Ω \ internalBonds (box r))) ?_ ?_
    (fun z => (Door.weight_sdiff o h z).symm) ?_ hf hg hF hG x
  · exact fun z w e => Door.weight_depends o h (fun _ he => mem_internal.mp he) z w e
  · exact fun z w e => Door.weight_depends o Finset.sdiff_subset (outside_support hr) z w e
  · intro x hx
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hx
    exact mem_region.mpr (Finset.mem_sdiff.mpr
      ⟨mem_region.mp hx,(Finset.mem_sdiff.mp (mem_region.mp hy)).2⟩)

/-- Sampling an infinite exterior with the common filling leaves exactly
the exterior variables that survived in the finite volume. -/
theorem sample_exterior {G : Observable}
    (hG : DependsOn G (S : Set Site)ᶜ) (Ω : Finset Site) :
    DependsOn (sample Ω G) (region Ω (Ω \ S) : Set ↥Ω) := by
  intro z w he
  refine hG (fun x hx => ?_)
  by_cases h : x ∈ Ω
  · simp only [fillRegion, dite_eq_left h]
    exact congrArg XY.point.symm (he ⟨x,h⟩ (mem_region.mpr (Finset.mem_sdiff.mpr ⟨h,hx⟩)))
  · simp only [fillRegion,dite_eq_right h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
