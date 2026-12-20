module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.DoubleBound

/-! Two arbitrary vector slots in a common ball. Keeping the dependence
on their sup norms explicit allows this estimate to be used with either
two ordinary slots or a differentiated slot and an ordinary slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wick

open Critical (RealTest)

open Function (update update_self update_of_ne update_comm)
variable {N : ℕ+} {n : ℕ} {μ : FieldLaw N} {i j : Fin n}
  {F G : (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ}

def CellBound (F : (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ) (i j : Fin n) : Prop :=
  ∀ f : Fin n → SpinTest N, ∃ D : ℝ, 0 < D ∧ ∀ (x : Point 2) (r M L : ℝ),
    0 < r → 0 ≤ M → 0 ≤ L → ∀ u v : SpinTest N,
    (∀ y, ‖u y‖ ≤ M) → (∀ y, ‖v y‖ ≤ L) →
    (∀ y, r < ‖y-x‖ → u y = 0) → (∀ y, r < ‖y-x‖ → v y = 0) →
    |F (update (update f i u) j v)| ≤ D * r^5 * M * L

theorem CellBound.symm (h : CellBound F i j) (hij : i ≠ j) : CellBound F j i := by
  intro f
  obtain ⟨D,hD,H⟩ := h f
  refine ⟨D,hD,fun x r M L hr hM hL u v hu hv hsu hsv => ?_⟩
  rw [update_comm hij.symm,mul_right_comm _ M L]
  exact H x r L M hr hL hM v u hv hu hsv hsu

theorem CellBound.sub (h : CellBound F i j) (g : CellBound G i j) :
    CellBound (F-G) i j := by
  intro f
  obtain ⟨C,hC,H⟩ := h f
  obtain ⟨D,hD,K⟩ := g f
  refine ⟨C+D,add_pos hC hD,fun x r M L hr hM hL u v hu hv hsu hsv => ?_⟩
  rw [sub_apply,add_mul,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (H x r M L hr hM hL u v hu hv hsu hsv)
    (K x r M L hr hM hL u v hu hv hsu hsv))

theorem CellBound.sub_sum {ι : Type*} (s : Finset ι)
    (K : ι → (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ) (h : CellBound F i j)
    (hk : ∀ k ∈ s, CellBound (K k) i j) : CellBound (F - ∑ k ∈ s, K k) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,add_comm (K a),← sub_sub]
    exact (ih (fun k hsk => hk k (Finset.mem_insert_of_mem hsk))).sub
      (hk a (Finset.mem_insert_self _ _))

theorem blockMoment_update_pair {s : Finset (Fin n)} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (μ : FieldLaw N) (f : Fin n → SpinTest N) (u v : SpinTest N) :
    blockMoment μ s (update (update f i u) j v) =
      ∫ ω, ω u * ω v * (∏ k ∈ (s.erase i).erase j, ω (f k)) ∂μ.toMeasure := by
  apply integral_congr_ae
  filter_upwards with ω
  rw [← Finset.mul_prod_erase _ _ hi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm,hj⟩ : j ∈ s.erase i),
    update_of_ne hij,update_self,update_self,← mul_assoc]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => ?_)
  obtain ⟨hkj,hs⟩ := Finset.mem_erase.mp hk
  rw [update_of_ne hkj,update_of_ne (Finset.mem_erase.mp hs).1]

theorem Realized.cellBound (h : Realized μ) (hij : i ≠ j) :
    CellBound (h.data.vectorMoment n) i j := by
  intro f
  let s := (Finset.univ.erase i).erase j
  let H (ω : Field N) := ∏ k ∈ s, ω (f k)
  have hH := h.data.integrable_finset_sq s f
  obtain ⟨_,_,_,he,hβ,_,hR,hl⟩ := h
  obtain ⟨D,hD,hd⟩ := exists_local_pair_bound he hβ hR hl
  let B := Real.sqrt (∫ ω, (H ω)^2 ∂μ.toMeasure)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨D * B + 1,by positivity,fun x r M L hr hM hL u v hu hv hu' hv' => ?_⟩
  rw [MomentData.vectorMoment_apply,← blockMoment_univ,
    blockMoment_update_pair (Finset.mem_univ _) (Finset.mem_univ _) hij]
  refine (hd H hH x r M L hr hM hL u v hu hv hu' hv').trans ?_
  change D * r^5 * M * L * B ≤ _
  rw [add_mul,add_mul,add_mul]
  exact le_add_of_le_of_nonneg (by exact le_of_eq (by ring)) (by positivity)

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
