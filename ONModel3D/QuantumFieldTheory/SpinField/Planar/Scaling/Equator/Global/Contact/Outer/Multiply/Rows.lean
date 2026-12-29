module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Read uniformly bounded matrices at a fixed physical precision
in all larger sample boxes of the same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Matrix UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator Topology

abbrev Sites := ℕ → Finset Sweep.Site
abbrev patch (A : Sites) : Patch := fun i _ => A i
abbrev low (A : Sites) (k : ℕ → ℕ) (p : Index) := block (k p.1) (A p.1)
abbrev upper (A : Sites) (k : ℕ → ℕ) (p : Index) := (patch A).bits p \ low A k p
abbrev Mat (s : Finset Bit) := Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℂ

structure Table (D : Index → Finset Bit) where
  matrix : ∀ p, Mat (D p)
  bounded : ∃ C : ℝ, ∀ p, ‖matrix p‖ ≤ C

variable {D : Index → Finset Bit} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {A : Sites} {k : ℕ → ℕ}

theorem fit (hV : (V : Filter Index) ≤ mesh U) (A : Sites) (k : ℕ → ℕ) :
    ∀ᶠ p in V, k p.1 ≤ p.2.2 ∧ (patch A).bits p ⊆ Patch.total p := by
  apply Filter.Eventually.filter_mono hV
  apply eventually_mesh.mpr
  filter_upwards with i
  filter_upwards [Equator.Plane.Limit.eventually_layer (A i)] with n hn
  exact (eventually_ge_atTop (k i)).mono fun _ hm => ⟨hm,Equator.Plane.block_mono le_rfl hn⟩

theorem low_bits {p : Index} (hk : k p.1 ≤ p.2.2) : low A k p ⊆ (patch A).bits p :=
  Equator.Plane.block_mono hk (Finset.Subset.refl _)

theorem first (hV : (V : Filter Index) ≤ mesh U) :
    Tendsto (fun p : Index => p.1) V U := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
  exact (eventually_mesh.mpr ((show ∀ᶠ i in U, i ∈ s from hs).mono fun _ hi =>
    .of_forall fun _ => .of_forall fun _ => hi)).filter_mono hV

namespace Table

variable (T : Table D)

def family : Ultra.operators Wave.Layer :=
  ⟨fun p => Edge.Coarse.act (D p) (T.matrix p) p,by
    obtain ⟨C,hC⟩ := T.bounded
    exact ⟨C,fun p => (Edge.Coarse.act_bound _ _).trans (hC p)⟩⟩

theorem family_apply {p : Index} (h : D p ⊆ Patch.total p) :
    T.family.val p = Wave.onRegion h (T.matrix p) :=
  Edge.Coarse.act_of_subset _ h

def read (V : Ultrafilter Index) : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer :=
  Ultra.operator V T.family

theorem norm_read (V : Ultrafilter Index) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ p in V, ‖T.matrix p‖ ≤ C) : ‖T.read V‖ ≤ C :=
  Ultra.norm_operator V hc (h.mono fun _ hp => (Edge.Coarse.act_bound _ _).trans hp)

theorem on_patch {P : Patch} (h : ∀ᶠ p in V, D p ⊆ P.bits p ∧ P.bits p ⊆ Patch.total p) :
    Wave.On V P T.family := by
  filter_upwards [h] with p ⟨hs,hp⟩
  obtain ⟨M,hM⟩ := Wave.enlarge hs hp (T.matrix p)
  exact ⟨hp,M,(T.family_apply (hs.trans hp)).trans hM⟩

theorem selfAdjoint (h : ∀ᶠ p in V, D p ⊆ Patch.total p ∧ star (T.matrix p) = T.matrix p) :
    IsSelfAdjoint (T.read V) := by
  refine (Ultra.operator_adjoint (A := T.family) (B := T.family) V ?_).symm
  filter_upwards [h] with p ⟨hs,hp⟩
  rw [T.family_apply hs,Recover.star_onRegion,hp]

end Table

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
