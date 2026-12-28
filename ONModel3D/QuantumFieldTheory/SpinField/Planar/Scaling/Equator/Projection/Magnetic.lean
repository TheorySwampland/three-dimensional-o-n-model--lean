module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Expansion

/-!
# Magnetic comparison on the unit diamond

Both variational problems live in the joint vacuum space. The only
two-point datum concerns the first component of this same field.
The dense comparison set may be larger than the real local space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular Complex Inversion
open ConformalFieldTheory.Ward (UnitDiamond)
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {D D₀ : Set (Point 2)} {P L : Set E}

theorem NoGain.of_dense (h : NoGain J D D₀ P) (hl : L ⊆ closure P) :
    NoGain J D D₀ L := by
  intro f hf y hy
  have hc : IsClosed {z : E |
      score (I • leg J 0 f) z ≤ optimum (I • leg J 0 f) (windows (leg J 0) D)} :=
    isClosed_le (by unfold score; fun_prop) continuous_const
  exact closure_minimal (fun _ hx => h f hf _ hx) hc (hl hy)

variable [CompleteSpace E] {M : VonNeumannAlgebra E} {W : JointDistribution 2 (Fin 2)}
    {Δ c : ℝ} {n : ℕ}
    (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    (hp : Pulses J M region) (he : Exchange J M region) (hw : J.Represents W)
    (ht : TwoPoint J Δ c) (hΔ : 0 ≤ Δ)

include hM hM' hp he hw ht hΔ

theorem unitDiamond (hP : (localSpace M J.vacuum.val : Set E) ⊆ closure P)
    (h : NoGain J region region P) (l : Fin n → Fin 2) :
    UnitDiamond Δ (W n l) := by
  obtain ⟨S⟩ := single_sector hp hM'
  exact S.unitDiamond hM hM' hp he hw Shift.region_open Shift.core_nhds Set.inter_subset_left
    (S.of_twoPoint ht hΔ).1 (Set.Subset.refl _) S.cyclic
    (localSpace M _).isClosed.closure_eq (h.of_dense hP) l

theorem unitDiamond_of_words {G : Set (E →L[ℂ] E)}
    (hm : (M : Set (E →L[ℂ] E)) ⊆ G.centralizer.centralizer)
    (hx : ∀ a ∈ Submonoid.closure (G ∪ star G), Expands J region a)
    (h : NoGain J region region (Submodule.span ℝ (trials J region) : Set E))
    (l : Fin n → Fin 2) : UnitDiamond Δ (W n l) :=
  unitDiamond hM hM' hp he hw ht hΔ (dense_of_expansion hm hx) h l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
