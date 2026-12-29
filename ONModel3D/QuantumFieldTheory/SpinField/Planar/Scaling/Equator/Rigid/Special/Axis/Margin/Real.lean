module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SpectralSector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SectorExhaust
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SpectralSector
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sector

/-! The compact real windows define a closed real subspace in the joint spectral Hilbert space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical MeasureTheory QFTInfra.Foundation Set UniqueCFT.Modular ClosedSubmodule
open Critical.Rotation (EnergyPoint)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

def realWindows (σ : Measure EnergyPoint) (D : Set (Point 2)) : ClosedSubmodule ℝ (Lp ℂ 2 σ) :=
  ⟨(Submodule.span ℝ (Projection.windows (spectralLeg σ) D)).topologicalClosure, isClosed_closure⟩

private theorem windows_mono (σ : Measure EnergyPoint) :
    Monotone (Projection.windows (spectralLeg σ)) := by
  intro D D' h _ hx
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨f,⟨hf.1,hf.2.trans h⟩,rfl⟩

theorem realWindows_mono (σ : Measure EnergyPoint) : Monotone (realWindows σ) :=
  fun _ _ h => Submodule.topologicalClosure_mono (Submodule.span_mono (windows_mono σ h))

theorem windows_subset_realWindows (σ : Measure EnergyPoint) (D : Set (Point 2)) :
    Projection.windows (spectralLeg σ) D ⊆ realWindows σ D :=
  fun _ hx => subset_closure (Submodule.subset_span hx)

theorem realWindows_exhausts {σ : Measure EnergyPoint} {D : Set (Point 2)}
    {U : ℕ → Set (Point 2)} (hmono : Monotone U) (hopen : ∀ n, IsOpen (U n))
    (hUnion : (⋃ n, U n) = D) :
    Projection.Axis.Exhausts (fun n => realWindows σ (U n)) (realWindows σ D) := by
  refine ⟨(realWindows_mono σ).comp hmono, ?_⟩
  let L (n : ℕ) := Submodule.span ℝ (Projection.windows (spectralLeg σ) (U n))
  have hL : Monotone L := fun _ _ h => Submodule.span_mono (windows_mono σ (hmono h))
  change closure (⋃ n, closure (L n : Set (Lp ℂ 2 σ))) =
    closure (Submodule.span ℝ (Projection.windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ))
  calc
    _ = closure (⋃ n, (L n : Set (Lp ℂ 2 σ))) := by
      apply le_antisymm
      · exact closure_minimal
          (iUnion_subset fun n => closure_mono (subset_iUnion (fun n => (L n : Set (Lp ℂ 2 σ))) n))
          isClosed_closure
      · exact closure_mono (iUnion_mono fun _ => subset_closure)
    _ = _ := by
      rw [← Submodule.coe_iSup_of_directed L hL.directed_le, ← hUnion,
        windows_iUnion (spectralLeg σ) hmono hopen, Submodule.span_iUnion]

variable {σ : Measure EnergyPoint} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {G : Ground E} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E}
    {O : Set UniqueCFT.Geometry.Wedge.Point}

theorem realWindows_inNet (hV : Crossing.InNet G V) (hO : IsOpen O) :
    ∀ x ∈ realWindows σ (wedgeCoordinates ⁻¹' O), V x ∈ Vacuum.network G O := by
  classical
  let L := Vacuum.network G O
  intro x hx
  refine closure_minimal ?_ (L.isClosed.preimage V.continuous) hx
  change Submodule.span ℝ _ ≤ L.toSubmodule.comap (V.toLinearMap.restrictScalars ℝ)
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  change V (spectralLeg σ F) ∈ L
  by_cases hv : MemLp (Reading.read (windowOf F)) 2 σ
  · refine hV O hO (windowOf F) (spectralLeg σ F) (windowOf_smooth F) (windowOf_compact hF.1)
      (spectralLeg_apply hv) ?_
    rw [windowOf_tsupport]
    rintro _ ⟨y,hy,rfl⟩
    simpa only [mem_preimage, location_event, wedgeCoordinates_apply] using hF.2 hy
  · rw [spectralLeg, dite_eq_right hv, map_zero]
    exact L.zero_mem

theorem realWindows_standard_of_dense (hV : Crossing.InNet G V) (hO : IsOpen O)
    (hnet : Standard (Vacuum.network G O))
    (hd : Dense (Submodule.span ℂ
      (Projection.windows (spectralLeg σ) (wedgeCoordinates ⁻¹' O)) : Set (Lp ℂ 2 σ))) :
    Standard (realWindows σ (wedgeCoordinates ⁻¹' O)) := by
  let K := realWindows σ (wedgeCoordinates ⁻¹' O)
  obtain ⟨L,hL⟩ := hnet
  have hmap (x : Lp ℂ 2 σ) (hx : x ∈ K) : V x ∈ L.toClosedSubmodule := by
    rw [hL]
    exact realWindows_inNet hV hO x hx
  have hsep : K ⊓ K.mulI = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨y,hy,he⟩ := mem_mulI_iff.mp hx.2
    have hi : V x ∈ L.toClosedSubmodule ⊓ L.toClosedSubmodule.mulI := by
      refine ⟨hmap _ hx.1, ?_⟩
      rw [he, map_smul]
      exact mulI_mem (hmap _ hy)
    rw [L.IsSeparating, mem_bot] at hi
    exact mem_bot.mpr (V.injective (hi.trans (map_zero V).symm))
  exact ⟨⟨K,hsep,cyclic_of_dense_span K (windows_subset_realWindows σ _) hd⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
