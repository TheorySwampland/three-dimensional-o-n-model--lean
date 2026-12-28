module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Definition
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! The real reflection space at one law. A bounded heat step represents
the radial energy. The label type contains just the nontrivial charges
which occur at this law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold

open Set
open scoped InnerProductSpace

/-- Energy `d` is detected at heat time one. -/
def level {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (d : ℝ) : Submodule ℝ E :=
  Module.End.eigenspace T.toLinearMap (Real.exp (-d))

/-- The span of the physical levels up to the indicated cutoff. -/
def band {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (L : ℝ) : Submodule ℝ E :=
  ⨆ d : Iic L, level T d

theorem level_le_band {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {d L : ℝ} (hd : d ≤ L) : level T d ≤ band T L :=
  le_iSup (fun e : Iic L => level T e) ⟨d, hd⟩

theorem band_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {d L : ℝ} (hd : d ≤ L) : band T d ≤ band T L :=
  iSup_le fun e => level_le_band (le_trans e.property hd)

/-- Spectral data of one physical space. The last two estimates are
the heat norm bound on a charge and the strict positivity of its ground
state against nonzero positive components. -/
structure Fiber where
  E : Type*
  [normed : NormedAddCommGroup E]
  [innerSpace : InnerProductSpace ℝ E]
  heat : E →L[ℝ] E
  symmetric : heat.toLinearMap.IsSymmetric
  finite : ∀ L, FiniteDimensional ℝ (band heat L)
  positive : Set E
  closed : IsClosed positive
  invariant : Submodule ℝ E
  invariant_closed : IsClosed (invariant : Set E)
  Charge : Type*
  project : Charge → E →L[ℝ] E
  bottom : Charge → ℝ
  ground : Charge → E
  unit : ∀ χ, ‖ground χ‖ = 1
  pos : ∀ χ, ground χ ∈ positive
  eigen : ∀ χ, ground χ ∈ level heat (bottom χ)
  own : ∀ χ, project χ (ground χ) = ground χ
  other : ∀ χ ψ, χ ≠ ψ → project ψ (ground χ) = 0
  pairing : ∀ χ v, ⟪project χ v, ground χ⟫_ℝ = ⟪v, ground χ⟫_ℝ
  commute : ∀ χ v, heat (project χ v) = project χ (heat v)
  norm_heat : ∀ χ v, ‖heat (project χ v)‖ ≤ Real.exp (-(bottom χ)) * ‖project χ v‖
  strict : ∀ χ v, v ∈ positive → project χ v ≠ 0 → 0 < ⟪project χ v, ground χ⟫_ℝ

attribute [instance] Fiber.normed Fiber.innerSpace Fiber.finite

namespace Fiber

variable (P : Fiber)

/-- All nonmagnetic bottom energies, without a common set of labels. -/
def bottoms : Set ℝ := range P.bottom

/-- The common kernel of the nontrivial charge projections. -/
def magnetic : Submodule ℝ P.E := ⨅ χ, LinearMap.ker (P.project χ).toLinearMap

theorem mem_magnetic {v : P.E} : v ∈ P.magnetic ↔ ∀ χ, P.project χ v = 0 :=
  Submodule.mem_iInf _

/-- The invariant magnetic subspace at energy three. -/
def cubic : Submodule ℝ P.E := (P.magnetic ⊓ P.invariant) ⊓ level P.heat 3

instance cubic_finite : FiniteDimensional ℝ P.cubic :=
  Submodule.finiteDimensional_of_le (show P.cubic ≤ band P.heat 3 from
    inf_le_right.trans (level_le_band le_rfl))

def multiplicity : ℕ := Module.finrank ℝ P.cubic

theorem ground_ne (χ : P.Charge) : P.ground χ ≠ 0 := by
  intro he
  have hu := P.unit χ
  rw [he, norm_zero] at hu
  exact zero_ne_one hu

theorem ground_not_magnetic (χ : P.Charge) : P.ground χ ∉ P.magnetic := by
  intro hg
  exact P.ground_ne χ ((P.own χ).symm.trans ((P.mem_magnetic.mp hg) χ))

theorem inner_ground (χ : P.Charge) {v : P.E} (hv : v ∈ P.magnetic) :
    ⟪v, P.ground χ⟫_ℝ = 0 := by
  rw [← P.pairing, P.mem_magnetic.mp hv χ, inner_zero_left]

/-- A nonzero component at energy `d` cannot have bottom above `d`.
This also applies to excited states of nonmagnetic charges. -/
theorem bottom_le {d : ℝ} {v : P.E} (hv : v ∈ level P.heat d)
    {χ : P.Charge} (hχ : P.project χ v ≠ 0) : P.bottom χ ≤ d := by
  have h := P.norm_heat χ v
  have he : P.heat v = Real.exp (-d) • v := Module.End.mem_eigenspace_iff.mp hv
  rw [P.commute, he, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp (le_of_mul_le_mul_right h (norm_pos_iff.mpr hχ)))

/-- A positive nonmagnetic eigenstate has a component pairing strictly
positively with a ground state. Symmetry of the heat step identifies
its energy, even when the state occupies more than one charge. -/
theorem mem_bottoms {d : ℝ} {v : P.E} (hv : v ∈ level P.heat d)
    (hpos : v ∈ P.positive) (hmag : v ∉ P.magnetic) : d ∈ P.bottoms := by
  obtain ⟨χ, hχ⟩ := not_forall.mp (mt P.mem_magnetic.mpr hmag)
  have hgt := P.strict χ v hpos hχ
  rw [P.pairing] at hgt
  refine ⟨χ, ?_⟩
  by_contra hne
  have ht : Real.exp (-d) ≠ Real.exp (-(P.bottom χ)) :=
    fun h => hne (neg_injective (Real.exp_injective h.symm))
  exact hgt.ne' (P.symmetric.orthogonalFamily_eigenspaces.pairwise ht.symm (P.eigen χ) _ hv)

end Fiber
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold
