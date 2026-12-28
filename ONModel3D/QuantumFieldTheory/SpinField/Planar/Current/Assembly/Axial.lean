module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition

/-!
# The axial measurement of the current coefficient

At spacing 1/n two parallel bonds n sites apart stand at distance one.
The longitudinal value of the vector two-point function is minus its
coefficient, so the axial measurement tends to the coefficient.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Current.Lattice (axialCoefficient)
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {C : ℝ}
  {G : Mixed}

private def pairSite (i : Fin 3) (n : ℕ) : Fin 2 → Site := ![0, Pi.single i (n : ℤ)]

private def pairPoint (i : Fin 3) : Config 2 2 := ![0, axis i]

private theorem point_injective (i : Fin 3) : Function.Injective (pairPoint i) := by
  have h : (0 : Point 2) ≠ axis i := fun h => by
    have := congrFun h i
    simp [axis] at this
  intro j k hj
  fin_cases j <;> fin_cases k
  · rfl
  · exact (h hj).elim
  · exact (h hj.symm).elim
  · rfl

private theorem cell_point (i : Fin 3) {n : ℕ} (hn : 1 ≤ n) :
    Collision.cell (mesh n) ∘ pairPoint i = pairSite i n := by
  have hv : (mesh n).val = (n : ℝ)⁻¹ := mesh_val hn
  funext j k
  fin_cases j
  · simp [Collision.cell, pairPoint, pairSite]
  · by_cases h : k = i
    · subst h
      simp [Collision.cell, pairPoint, pairSite, axis, hv]
    · simp [Collision.cell, pairPoint, pairSite, axis, h]

private theorem correlation_axis (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (i : Fin 3) {n : ℕ} (hn : 1 ≤ n) :
    latticeCorrelation ν (observable z) (mesh n) ![vector i, vector i] (pairSite i n) =
      -axialCoefficient ν i n := by
  have hv : (mesh n).val = (n : ℝ)⁻¹ := mesh_val hn
  have he (x : Site) (σ : SpinConfiguration 2) :
      observable z (mesh n) (vector i) x σ = (n : ℝ) ^ 2 * bond betaChi i x σ := by
    simp [observable, vector, axis, hv, Pi.single_apply]
  simp only [latticeCorrelation, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    he, pairSite, axialCoefficient, bondPair]
  rw [neg_mul, neg_neg, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  ring

/-- The axial measurement along every coordinate axis has the same limit. -/
theorem axial_tendsto (hs : HasLatticeCorrelations ν (observable z) G)
    (h₂ : HasCurrentTwoPoint G C) (i : Fin 3) :
    Tendsto (axialCoefficient ν i) atTop (𝓝 C) := by
  have hu := hs 2 ![vector i, vector i] [] {pairPoint i} isCompact_singleton
    (by rintro _ rfl; exact point_injective i)
  have hm : Tendsto mesh atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    have h : ∀ᶠ k in atTop, (mesh k).val < b.val :=
      (show Tendsto (fun k => (mesh k).val) atTop (𝓝 0) from mesh_vanishing).eventually
        (gt_mem_nhds b.property)
    exact h.mono fun k hk => hk.le
  have ht := (hu.tendsto_at (Set.mem_singleton _)).comp hm
  have hp : G 2 ![vector i, vector i] (pairPoint i) = -C := by
    have h : (0 : Point 2) ≠ axis i := (point_injective i).ne zero_ne_one
    have hr : radius ((0 : Point 2) - axis i) = 1 := by
      rw [zero_sub]
      simp [radius, axis, Pi.single_apply]
    have h' := h₂ i i 0 (axis i) h
    simp only [hr] at h'
    refine h'.trans ?_
    simp [axis]
    ring
  change Tendsto (fun n => latticeCorrelation ν (observable z) (mesh n) ![vector i, vector i]
    (Collision.cell (mesh n) ∘ pairPoint i)) atTop (𝓝 (G 2 ![vector i, vector i] (pairPoint i)))
    at ht
  rw [hp] at ht
  have hn := ht.neg
  rw [neg_neg] at hn
  refine hn.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn₁
  rw [cell_point i hn₁, correlation_axis ν z i hn₁, neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
