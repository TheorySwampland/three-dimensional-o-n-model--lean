module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Level

/-! The signed average of the actual input atoms opens to exactly the average of their open states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Atom

open Recovery.Letter.Restart.Symmetry (Signed)
open Slot (Local)
open scoped Classical

variable {κ ι J : Type} [Fintype ι] [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {u : ℝ} {b : Book κ} {L : Space J →ₗ[J] J}
    {D : Module.End J (κ → J)} (I : Fin 2 → Atom ι F u) (t : Trace ι J)

theorem interior (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (ha : Fit F) (a : Atom ι F u) :
    a.openState t (b.localState L D F u) ∈ inside J := by
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (b.interior L D ha (a.label i).property.1)

variable (ha : Fit F) (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y)
    (hs : Similar L) (hi : Orbit.Invariant b J) (hg : ∀ g, Keeps L g)

include ha he hd hs hi hg

theorem orbit_state (i : Fin 2) :
    (orbit I i).openState t (b.localState L D F u) =
      Orbit.mean (fun j => (I j).openState t (b.localState L D F u)) i := by
  rw [openState,orbit_sum I i (fun w c => t.take c • b.localState L D F u w),Orbit.mean,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [openState,map_sum,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [t.const_mul _ ((I (g.perm i)).analytic j),map_smul]
  have hh := Book.sign_state ha ((I (g.perm i)).label j).property he hd hs hi (hg g⁻¹)
  unfold Book.localState
  rw [hh,multiplier,map_mul,map_mul]
  simp only [Orbit.turn,smul_smul]
  congr 1
  ac_rfl

theorem orbit_carries (g : Signed (Fin 2)) :
    Carries (fun i => (orbit I i).openState t (b.localState L D F u)) g := by
  simp only [orbit_state I t ha he hd hs hi hg]
  exact Orbit.carries _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Atom
end
