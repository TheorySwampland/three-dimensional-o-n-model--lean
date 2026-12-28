module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Product

/-!
# Products with averaged factors and with coefficient one

A square integrable function of the outside gives the same pairing with a
product over separated cubes and with the product of the averages over the
double cubes. For at least one cube the coefficients of the finite sums can
be absorbed in the first factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r m : ℕ} {Z : Observable}
  {p : Fin m → Site} {Y : Fin m → Observable}

theorem wall_cube (hr : 0 < r) {X : Observable} (hX : IsCube X r) :
    IsCube (Displacement.Report.wall (2 * r) X) (2 * r) :=
  ⟨⟨(hX.unit.bounded.gibbsAverage _).1, Displacement.Report.estimate _ hX.unit.bound⟩,
    Displacement.Report.support hX.unit.measurable (by omega)
      (hX.dep.mono (Finset.coe_subset.mpr (box_mono (by omega))))⟩

/-- All factors of a product can be averaged against the outside. -/
theorem wall_word (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hp : Spread p r)
    (hY : ∀ i, IsCube (Y i) r) (hZ : IsTest ν Z) (he : DependsOn Z (beyond p r)) :
    (∫ σ, Z σ * boxWord p Y σ ∂ν.toMeasure) =
      ∫ σ, Z σ * boxWord p (fun i => Displacement.Report.wall (2 * r) (Y i)) σ ∂ν.toMeasure := by
  let W (s : Finset (Fin m)) (i : Fin m) : Observable :=
    if i ∈ s then Displacement.Report.wall (2 * r) (Y i) else Y i
  have hW (s : Finset (Fin m)) (i : Fin m) : IsCube (W s i) (2 * r) := by
    unfold W
    split
    · exact wall_cube hr (hY i)
    · exact ⟨(hY i).unit, (hY i).dep.mono (Finset.coe_subset.mpr (box_mono (by omega)))⟩
  let V (s : Finset (Fin m)) (i : Fin m) : Observable :=
    fun σ => ∏ j ∈ Finset.univ.erase i, W s j (shift (p j) σ)
  have hV (s : Finset (Fin m)) (i : Fin m) : IsUnit (V s i) := by
    refine ⟨Finset.measurable_fun_prod _ fun j _ =>
      (hW s j).unit.measurable.comp (continuous_shift (p j)).measurable, fun σ => ?_⟩
    simp only [V]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => (hW s j).unit.bound _
  have hsplit (s : Finset (Fin m)) (i : Fin m) (σ : SpinConfiguration 2) :
      boxWord p (W s) σ = W s i (shift (p i) σ) * V s i σ :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hall (s : Finset (Fin m)) : (∫ σ, Z σ * boxWord p (W s) σ ∂ν.toMeasure) =
      ∫ σ, Z σ * boxWord p Y σ ∂ν.toMeasure := by
    induction s using Finset.induction_on with
    | empty => simp [W]
    | @insert i s hi ih =>
      have hV' : V (insert i s) i = V s i := by
        funext σ
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [W, Finset.mem_insert, (Finset.mem_erase.mp hj).1, false_or]
      have h₁ : W (insert i s) i = gibbsAverage (box (2 * r - 1)) (Y i) := by
        simp only [W, Finset.mem_insert_self, ite_true, Displacement.Report.wall]
      have h₂ : W s i = Y i := by simp only [W, hi, ite_false]
      obtain ⟨hT, -⟩ := hZ.mul (hV s i)
      have hd : DependsOn (fun σ => Z σ * V s i σ) {u | u - p i ∉ box (2 * r - 1)} := by
        intro σ τ h
        refine congrArg₂ (· * ·) (he fun u hu => h u (hu i)) (Finset.prod_congr rfl fun j hj => ?_)
        refine (hW s j).dep fun v hv => h (p j + v) fun hm => ?_
        exact spread_apart hp (Finset.mem_erase.mp hj).1.symm (a := 2 * r - 1) (b := 2 * r)
          (by omega) hm (by rwa [add_sub_cancel_left])
      have h := moved_average hν (p i) (box (2 * r - 1)) (hY i).unit.bounded hT.measurable
        hT.integrable hd
      rw [← ih]
      simp only [hsplit _ i, hV', h₁, h₂]
      simpa only [mul_left_comm] using h
  have h := hall Finset.univ
  simp only [W, Finset.mem_univ, ite_true] at h
  exact h.symm

/-- Finite sums of products for at least one cube. -/
theorem finite_products (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ r : ℕ in atTop, ∀ p : Fin m → Site, Spread p r →
      ∀ F : Observable, IsUnit F → DependsOn F (inside p r) →
        ∃ Y : Fin N → Fin m → Observable, (∀ s i, IsCube (Y s i) r) ∧
          ∀ Z : Observable, IsTest ν Z → DependsOn Z (beyond p r) →
            |∫ σ, Z σ * (F σ - ∑ s, boxWord p (Y s) σ) ∂ν.toMeasure| ≤
              ε * √(∫ σ, Z σ ^ 2 ∂ν.toMeasure) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  obtain ⟨N, hN⟩ := finite_sums hν ht (n + 1) hε
  refine ⟨N, hN.mono fun r h p hp F hF hd => ?_⟩
  obtain ⟨c, Y, hc, hY, hz⟩ := h p hp F hF hd
  let X (s : Fin N) : Observable := fun σ => c s * Y s 0 σ
  have hX (s : Fin N) : IsCube (X s) r := by
    refine ⟨⟨(hY s 0).unit.measurable.const_mul _, fun σ => ?_⟩, fun σ τ h =>
      congrArg (c s * ·) ((hY s 0).dep h)⟩
    simp only [X, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc s)).trans ((hY s 0).unit.bound σ)
  refine ⟨fun s => Fin.cons (X s) (Fin.tail (Y s)), fun s i => ?_, fun Z hZ hZd => ?_⟩
  · induction i using Fin.cases with
    | zero => exact hX s
    | succ i => exact hY s i.succ
  · have hw (s : Fin N) (σ : SpinConfiguration 2) :
        boxWord p (Fin.cons (X s) (Fin.tail (Y s))) σ = c s * boxWord p (Y s) σ := by
      rw [word_cons, ← Fin.cons_self_tail (Y s), word_cons]
      exact mul_assoc _ _ _
    simp only [hw]
    exact hz Z hZ hZd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
