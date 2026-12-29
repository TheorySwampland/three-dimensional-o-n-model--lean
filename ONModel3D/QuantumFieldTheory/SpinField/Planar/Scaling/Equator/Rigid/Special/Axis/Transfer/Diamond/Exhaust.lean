module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Exhaust

/-! An increasing family of finite diamonds exhausts the physical past-cone space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Filter Set
open UniqueCFT.Modular.Inclusion (Ground)

theorem diamond_exhausts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (G : Ground E) {a : ℕ → ℝ} (hm : Monotone a)
    (ha : Tendsto a atTop atTop) (b : ℝ) :
    Projection.Axis.Exhausts (fun n => Vacuum.network G (Margin.wedgeCoordinates '' diamond (a n) b))
      (Vacuum.network G (Margin.wedgeCoordinates '' past b)) := by
  let V (n : ℕ) : Region := Margin.wedgeCoordinates '' diamond (a n) b
  let U : Region := Margin.wedgeCoordinates '' past b
  have hmono : Monotone V := fun _ _ h => image_mono (diamond_mono b (hm h))
  have hsub (n : ℕ) : V n ⊆ U := image_mono (diamond_subset_past (a n) b)
  have hv (n : ℕ) : IsOpen (V n) :=
    Margin.wedgeCoordinates.toHomeomorph.isOpenMap _ (diamond_open (a n) b)
  have hu : IsOpen U := Margin.wedgeCoordinates.toHomeomorph.isOpenMap _ (past_open b)
  have hUnion : (⋃ n, V n) = U := by
    change (⋃ n, Margin.wedgeCoordinates '' diamond (a n) b) = Margin.wedgeCoordinates '' past b
    rw [← image_iUnion, diamond_iUnion ha]
  have hcover : Covers U V := by
    intro p hp
    rw [← hUnion] at hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    exact ⟨V n, hv n, hn, (eventually_ge_atTop n).mono fun k hk => hmono hk⟩
  refine ⟨fun _ _ h => Vacuum.mono G (hmono h), ?_⟩
  change closure (⋃ n, (Vacuum.network G (V n) : Set E)) = (Vacuum.network G U : Set E)
  apply Set.Subset.antisymm
  · exact closure_minimal (iUnion_subset fun n => Vacuum.mono G (hsub n))
      (Vacuum.network G U).isClosed
  · intro x hx
    obtain ⟨X, hX, hlim⟩ := Vacuum.inside G hu hcover x hx
    exact isClosed_closure.mem_of_tendsto hlim
      (Eventually.of_forall fun n => subset_closure (mem_iUnion.mpr ⟨n,hX n⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
