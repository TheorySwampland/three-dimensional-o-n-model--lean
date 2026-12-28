module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber

/-! On an identified finite physical band the magnetic space of the
moving law is the common kernel of some of the limit projections. The
surviving set can change at every index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold

open Set
open scoped InnerProductSpace

/-- Identification up to one cutoff. The linear map is unrestricted off
the band. The selected charges describe the fixed space of the subgroup
on this band, without identifying individual moving characters. -/
structure BandMap (P Q : Fiber) (M : ℝ) where
  move : Q.E →ₗ[ℝ] P.E
  inner : ∀ x ∈ band Q.heat M, ∀ y ∈ band Q.heat M,
    ⟪move x, move y⟫_ℝ = ⟪x, y⟫_ℝ
  onto : (band Q.heat M).map move = band P.heat M
  active : Set P.Charge
  fixed : ∀ x ∈ band Q.heat M,
    x ∈ Q.magnetic ↔ ∀ χ ∈ active, P.project χ (move x) = 0

namespace BandMap

variable {P Q : Fiber} {M r : ℝ} (U : BandMap P Q M)

theorem mem {x : Q.E} (hx : x ∈ band Q.heat M) :
    U.move x ∈ band P.heat M := U.onto ▸ Submodule.mem_map_of_mem hx

theorem norm {x : Q.E} (hx : x ∈ band Q.heat M) : ‖U.move x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, U.inner x hx x hx, ← norm_eq_sqrt_real_inner]

/-- Fixed magnetic preparations in the limiting band can be pulled
back to magnetic preparations at each moving law. -/
theorem lift {x : P.E} (hx : x ∈ band P.heat M) (hm : x ∈ P.magnetic) :
    ∃ y ∈ band Q.heat M, y ∈ Q.magnetic ∧ U.move y = x := by
  rw [← U.onto] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, (U.fixed _ hy).mpr (fun χ _ => P.mem_magnetic.mp hm χ), rfl⟩

theorem inner_ground (χ : Q.Charge) (hχ : Q.bottom χ ≤ M) {x : P.E}
    (hx : x ∈ band P.heat M) (hm : x ∈ P.magnetic) :
    ⟪x, U.move (Q.ground χ)⟫_ℝ = 0 := by
  obtain ⟨y, hy, hym, rfl⟩ := U.lift hx hm
  rw [U.inner y hy _ (level_le_band hχ (Q.eigen χ)), Q.inner_ground χ hym]

/-- Equality of magnetic subspaces below a regular cutoff follows from
the one-sided rank bound and the physical band identification. -/
theorem low_eq (hr : r ≤ M) (he : (band Q.heat r).map U.move = band P.heat r)
    (hrank : Module.finrank ℝ (Q.magnetic ⊓ band Q.heat r : Submodule ℝ Q.E) ≤
      Module.finrank ℝ (P.magnetic ⊓ band P.heat r : Submodule ℝ P.E)) :
    P.magnetic ⊓ band P.heat r = (Q.magnetic ⊓ band Q.heat r).map U.move := by
  let : FiniteDimensional ℝ (Q.magnetic ⊓ band Q.heat r : Submodule ℝ Q.E) :=
    Submodule.finiteDimensional_of_le inf_le_right
  apply Submodule.eq_of_le_of_finrank_le _ ((Submodule.finrank_map_le _ _).trans hrank)
  rintro x ⟨hm, hx⟩
  rw [← he] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, ⟨(U.fixed _ (band_mono hr hy)).mpr (fun χ _ => P.mem_magnetic.mp hm χ), hy⟩, rfl⟩

/-- If a charge dropped out of the subgroup tests, its entire ground
state would enter the moving magnetic band. A low ground state is ruled
out by the low-band rank estimate, even when it has cubic excitations. -/
theorem active_of_low (hr : r ≤ M) (he : (band Q.heat r).map U.move = band P.heat r)
    (hrank : Module.finrank ℝ (Q.magnetic ⊓ band Q.heat r : Submodule ℝ Q.E) ≤
      Module.finrank ℝ (P.magnetic ⊓ band P.heat r : Submodule ℝ P.E))
    {χ : P.Charge} (hχ : P.bottom χ ≤ r) : χ ∈ U.active := by
  by_contra hn
  have hmem : P.ground χ ∈ band P.heat r := level_le_band hχ (P.eigen χ)
  rw [← he] at hmem
  obtain ⟨y, hy, hgy⟩ := hmem
  have hym : y ∈ Q.magnetic := by
    apply (U.fixed _ (band_mono hr hy)).mpr
    intro ψ hψ
    rw [hgy]
    exact P.other χ ψ (fun h => hn (h ▸ hψ))
  have hmg : P.ground χ ∈ P.magnetic ⊓ band P.heat r := by
    rw [U.low_eq hr he hrank]
    exact ⟨y, ⟨hym, hy⟩, hgy⟩
  exact P.ground_not_magnetic χ hmg.1

end BandMap
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold
