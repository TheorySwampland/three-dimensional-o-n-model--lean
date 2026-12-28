module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Lower

/-!
# The ratio of magnetic units at two proportional spacings
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Geometry
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed.Construction (HasSpinKernelLimit spinKernelLimit_of_conformal)
open Current.Lattice.Bound (IsLimit)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {ρ : Spacing} {α β : ℕ → Spacing}
    {f g : RealTest} {G : Mixed}

/-- The two-point function on one lattice displacement fixes the ratio. -/
theorem unit_ratio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hα : Vanishing α) (hβ : Vanishing β)
    (hr : ∀ k, (β k).val = ρ.val * (α k).val) :
    Tendsto (fun k => ((z (β k)).val / (z (α k)).val) ^ 2) atTop (𝓝 (ρ.val ^ (-2 * Δ))) := by
  have hρ : 0 < ρ.val := ρ.property
  let v : Point 2 := Pi.single 0 1
  have hv : v ≠ 0 := fun he => by simpa [v] using congrFun he 0
  have hv₁ : radius v = 1 := by simp [v, radius, Fin.sum_univ_three]
  let x (k : ℕ) : Fin 2 → Site := ![0, Scaling.Collision.cell (α k) v]
  have hx : Tendsto (fun k => Stress.position (α k) ∘ x k) atTop (𝓝 ![0, v]) := by
    have h₁ := Current.Lattice.Bound.tendsto_cell (n := 2) hα (tendsto_const_nhds (x := ![0, v]))
    refine h₁.congr fun k => ?_
    funext j
    fin_cases j
    · funext i
      simp [x, Stress.position, Scaling.Collision.cell]
    · rfl
  have hx' : Tendsto (fun k => Stress.position (β k) ∘ x k) atTop (𝓝 ![0, ρ.val • v]) := by
    have h₂ := hx.const_smul ρ.val
    have he : ρ.val • ![(0 : Point 2), v] = ![0, ρ.val • v] := by
      funext j
      fin_cases j <;> simp
    rw [he] at h₂
    refine h₂.congr fun k => ?_
    funext j i
    simp only [Pi.smul_apply, Function.comp_apply, Stress.position, smul_eq_mul, hr k]
    ring
  have hi (w : Point 2) (hw : w ≠ 0) : Function.Injective ![(0 : Point 2), w] := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd he hw.symm | exact absurd he hw
  have hsv : ρ.val • v ≠ 0 := smul_ne_zero hρ.ne' hv
  have hK := spinKernelLimit_of_conformal hν hS h 2
  let l : Fin 2 → Fin 2 := ![0, 0]
  have t₁ := hK l _ (hi v hv) α hα x hx
  have t₂ := hK l _ (hi _ hsv) β hβ x hx'
  have e (w : Point 2) (hw : w ≠ 0) : K 2 l ![0, w] = radius w ^ (-2 * Δ) := by
    refine (h.normalization 0 0 0 w hw.symm).trans ?_
    rw [ite_eq_left rfl, interaction_radius, zero_sub, radius_neg]
  rw [e v hv, hv₁, Real.one_rpow] at t₁
  rw [e _ hsv, radius_smul hρ.le, hv₁, mul_one] at t₂
  have ht := t₂.div t₁ one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [t₁.eventually_ne one_ne_zero] with k hk
  have hm := (mul_ne_zero_iff.mp hk).2
  rw [Pi.div_apply, mul_div_mul_right _ _ hm, div_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
