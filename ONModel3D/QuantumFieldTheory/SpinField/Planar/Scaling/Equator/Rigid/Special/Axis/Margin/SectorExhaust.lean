module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Exhaust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Leg
import Mathlib.Topology.Compactness.Compact

/-! Compact real test windows exhaust the standard real space along increasing open sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Set Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection (Sector)

theorem windows_iUnion {H : Type*} (b : RealTest → H) {U : ℕ → Set (Point 2)}
    (hmono : Monotone U) (hopen : ∀ n, IsOpen (U n)) :
    Projection.windows b (⋃ n, U n) = ⋃ n, Projection.windows b (U n) := by
  ext x
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨n,hn⟩ := hf.1.elim_directed_cover U hopen hf.2 hmono.directed_le
    exact mem_iUnion.mpr ⟨n,f,⟨hf.1,hn⟩,rfl⟩
  · intro hx
    obtain ⟨n,f,hf,rfl⟩ := mem_iUnion.mp hx
    exact ⟨f,⟨hf.1,hf.2.trans (subset_iUnion U n)⟩,rfl⟩

theorem sector_exhausts {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 E (Fin 2)} {D : Set (Point 2)} {U : ℕ → Set (Point 2)}
    (hmono : Monotone U) (hopen : ∀ n, IsOpen (U n)) (hUnion : (⋃ n, U n) = D)
    (S : Sector J D H) (A : ∀ n, Sector J (U n) H) (hv : ∀ n, (A n).vector = S.vector) :
    Projection.Axis.Exhausts (fun n => (A n).space.toClosedSubmodule) S.space.toClosedSubmodule := by
  have hclosure (n : ℕ) :
      ((A n).space.toClosedSubmodule : Set H) = closure (Projection.windows S.vector (U n)) := by
    rw [← (A n).full, hv n]
  refine ⟨?_,?_⟩
  · intro i j hij x hx
    change x ∈ ((A i).space.toClosedSubmodule : Set H) at hx
    change x ∈ ((A j).space.toClosedSubmodule : Set H)
    rw [hclosure i] at hx
    rw [hclosure j]
    refine closure_mono ?_ hx
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,⟨hf.1,hf.2.trans (hmono hij)⟩,rfl⟩
  · calc
      closure (⋃ n, ((A n).space.toClosedSubmodule : Set H)) =
          closure (⋃ n, closure (Projection.windows S.vector (U n))) := by simp_rw [hclosure]
      _ = closure (⋃ n, Projection.windows S.vector (U n)) := by
        apply le_antisymm
        · exact closure_minimal
            (iUnion_subset fun n => closure_mono
              (subset_iUnion (fun k => Projection.windows S.vector (U k)) n)) isClosed_closure
        · exact closure_mono (iUnion_mono fun _ => subset_closure)
      _ = (S.space.toClosedSubmodule : Set H) := by
        rw [← windows_iUnion S.vector hmono hopen, hUnion, S.full]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
