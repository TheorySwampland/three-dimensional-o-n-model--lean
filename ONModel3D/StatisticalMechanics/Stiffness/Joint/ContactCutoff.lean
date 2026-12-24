module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactEnergy
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.BalanceBasic
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Balance
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Contact

/-! Cutoffs equal to one near a compact set. Their derivatives are supported away
from this set. A local form that vanishes when the first slot runs over the
components of a gradient vanishes identically: with a cutoff `χ` the constant
vector `χ e_i` is locally the gradient of `x_i χ`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

/-- A cutoff which equals one on an open set. -/
structure IsCutoff (χ : RealTest) (V U : Set (Point 2)) : Prop where
  isOpen : IsOpen V
  compact : HasCompactSupport (⇑χ)
  subset : tsupport (⇑χ) ⊆ U
  one : ∀ x ∈ V, χ x = 1

theorem exists_cutoff {U K : Set (Point 2)} (hU : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U) :
    ∃ (V : Set (Point 2)) (χ : RealTest), K ⊆ V ∧ IsCutoff χ V U := by
  obtain ⟨V,hV,hkv,hvu,hc⟩ := exists_open_between_and_isCompact_closure hk hU hku
  obtain ⟨χ,h1,h2,h3⟩ := exists_contact_cutoff hU hc hvu
  exact ⟨V,χ,hkv,hV,h1,h2,fun x hx => h3 x (subset_closure hx)⟩

namespace IsCutoff

variable {χ : RealTest} {V U : Set (Point 2)} (h : IsCutoff χ V U)

include h

theorem subset_open : V ⊆ U := fun x hx =>
  h.subset (subset_tsupport (⇑χ) (by simp [h.one x hx]))

theorem disjoint_derivative (k : Fin 3) : Disjoint V (tsupport (⇑(axisDerivative k χ))) := by
  have h1 (x) (hx : x ∈ V) : axisDerivative k χ x = 0 := by
    have he : ⇑χ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy using h.one y hy
    change fderiv ℝ (⇑χ) x (Pi.single k 1) = 0
    rw [he.fderiv_eq, fderiv_fun_const]
    rfl
  have h2 : tsupport (⇑(axisDerivative k χ)) ⊆ Vᶜ :=
    closure_minimal (fun x hx hv => hx (h1 x hv)) h.isOpen.isClosed_compl
  exact Set.disjoint_left.mpr fun x hx hs => h2 hs hx

theorem mul_eq {f : RealTest} (hf : tsupport (⇑f) ⊆ V) : testMul f χ = f := by
  ext x
  rw [testMul_apply]
  by_cases hx : f x = 0
  · rw [hx, zero_mul]
  · rw [h.one x (hf (subset_tsupport (⇑f) hx)), mul_one]

theorem compact_derivative (k : Fin 3) : HasCompactSupport (⇑(axisDerivative k χ)) :=
  compact_axisDerivative k h.compact

theorem subset_derivative (k : Fin 3) : tsupport (⇑(axisDerivative k χ)) ⊆ U :=
  (tsupport_axisDerivative_subset k χ).trans h.subset

end IsCutoff

theorem compact_coord (a : Fin 3) {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(coord a f)) :=
  hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_coord_subset a f)

theorem coord_comm (a b : Fin 3) (f : RealTest) : coord a (coord b f) = coord b (coord a f) := by
  ext y
  simp only [coord_apply]
  ring

theorem coord_testMul (a : Fin 3) (f g : RealTest) : coord a (testMul f g) = testMul f (coord a g) := by
  ext y
  simp only [coord_apply, testMul_apply]
  ring

theorem testMul_comm (f g : RealTest) : testMul f g = testMul g f := by
  ext y
  simp only [testMul_apply, mul_comm]

/-- Local forms which annihilate gradients in the first slot vanish. -/
theorem eq_zero_of_gradient {T : Fin 3 → RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ} {U : Set (Point 2)}
    (hU : IsOpen U) (hT : ∀ i, LocalForm (T i) U)
    (hg : ∀ g ψ, ∑ i, T i (axisDerivative i g) ψ = 0) (i : Fin 3) {f g : RealTest}
    (hf : HasCompactSupport (⇑f)) (hgc : HasCompactSupport (⇑g)) (hfu : tsupport (⇑f) ⊆ U)
    (hgu : tsupport (⇑g) ⊆ U) : T i f g = 0 := by
  obtain ⟨V,χ,hkv,hχ⟩ := exists_cutoff hU (hf.isCompact.union hgc.isCompact)
    (Set.union_subset hfu hgu)
  have h1 : testMul f χ = f := hχ.mul_eq (Set.subset_union_left.trans hkv)
  rw [← h1, (hT i).balance f χ g hχ.compact hgc hχ.subset hgu]
  let ψ := testMul f g
  have hψ : HasCompactSupport (⇑ψ) := hasCompactSupport_testMul_right _ hgc
  have hψv : tsupport (⇑ψ) ⊆ V :=
    (tsupport_testMul_right _ _).trans (Set.subset_union_right.trans hkv)
  have h2 := hg (coord i χ) ψ
  have h3 (k : Fin 3) : T k (coord i (axisDerivative k χ)) ψ = 0 := by
    refine (hT k).separated _ _ (compact_coord i (hχ.compact_derivative k)) hψ
      ((tsupport_coord_subset _ _).trans (hχ.subset_derivative k))
      (hψv.trans hχ.subset_open) ?_
    exact ((hχ.disjoint_derivative k).mono hψv (tsupport_coord_subset _ _)).symm
  simp only [axisDerivative_coord, map_add, LinearMap.add_apply, h3, add_zero] at h2
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => by simp [hk]] at h2
  simpa only [ite_true] using h2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
