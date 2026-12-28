module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Envelope

/-! # Uniform deletion of collision rows inside any fixed multiple of the box -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C δ ε : ℝ}
    {k A d r n : ℕ}

def SmallRows (ν : ProbabilityMeasure (SpinConfiguration 2)) (A r : ℕ) (l : Fin k → Fin 2)
    (B δ ε : ℝ) : Prop :=
  ∀ (Y : Finset (Fin k → Site)) (p : (Fin k → Site) → ℝ),
    (∀ x ∈ Y, ∀ i, x i ∈ box (A*r)) →
    (∀ x ∈ Y, |p x| ≤ B^k) →
    (∀ x ∈ Y, ∃ i j, i ≠ j ∧ dist (x i) (x j) < δ * r) →
    (∫ σ, |row l Y p σ|^2 ∂ν.toMeasure) ≤ ε^2

theorem small_rows (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (A : ℕ) (hC : 0 < C) (hε : 0 < ε)
    (l : Fin k → Fin 2) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ r : ℕ in atTop,
      SmallRows ν A r l (C * Report.scale z r) (gap n) ε := by
  obtain ⟨f,hf,hg,hb⟩ := Report.smooth_majorant (A:ℝ) C hC.le
  let g : Fin k → RealTest := fun _ => f
  have hc : ∀ i, HasCompactSupport ⇑(g i) := fun _ => hf
  have hh := Report.collision_small hν hS h mesh_vanishing (Fin.append l l)
    (append_compact hc) (sq_pos_of_pos hε)
  filter_upwards [hh] with n hn
  filter_upwards [hn, eventually_gt_atTop 0] with r hr hr' Y p hY hp hm
  refine le_trans ?_ ((le_abs_self _).trans hr.le)
  refine row_le_grid hν l n hc (fun _ => hg) (fun x hx => ?_)
    (fun x hx => mask_zero hr' le_rfl (hm x hx))
  exact coefficient (f := g) (p := p) (x := x) hC.le (hp x hx)
    (fun i => hb _ (site_bound hr' (hY x hx i)))

end Approximation

open Approximation
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C ε : ℝ}

/-- The table entries are measured in the magnetic field unit at the mesh. -/
theorem collision_bound_scaled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (A d : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop, ∀ k ≤ d, ∀ l : Fin k → Fin 2,
      SmallRows ν A r l (C * Report.scale z r) δ ε := by
  have hall : ∀ᶠ n : ℕ in atTop, ∀ k ≤ d, ∀ l : Fin k → Fin 2,
      ∀ᶠ r : ℕ in atTop, SmallRows ν A r l (C * Report.scale z r) (gap n) ε := by
    refine (eventually_all_finite (Set.finite_Iic d)).mpr fun _ _ =>
      eventually_all.mpr fun l => small_rows hν hS h A hC hε l
  obtain ⟨n,hn⟩ := hall.exists
  refine ⟨gap n,gap_pos n,(eventually_all_finite (Set.finite_Iic d)).mpr fun k hk =>
    eventually_all.mpr fun l => hn k hk l⟩

/-- Signed coefficients need not factor across sites. Only an amplitude
bound and the presence of one close pair in each tuple are used. -/
theorem collision_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (A d : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop, ∀ k ≤ d, ∀ l : Fin k → Fin 2,
      ∀ (Y : Finset (Fin k → Site)) (p : (Fin k → Site) → ℝ),
        (∀ x ∈ Y, ∀ i, x i ∈ box (A*r)) →
        (∀ x ∈ Y, |p x| ≤ (C / Report.unit ν r)^k) →
        (∀ x ∈ Y, ∃ i j, i ≠ j ∧ dist (x i) (x j) < δ * r) →
        (∫ σ, |∑ x ∈ Y, p x * ∏ i, (σ (x i)).val (l i)|^2 ∂ν.toMeasure) ≤ ε^2 := by
  obtain ⟨L,hL,hu⟩ := unit_comparison hν hS h
  obtain ⟨δ,hδ,he⟩ := collision_bound_scaled hν hS h A d (mul_pos hC hL) hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he,hu] with r hr ht k hk l Y p hY hp hm
  refine hr k hk l Y p hY (fun x hx => (hp x hx).trans ?_) hm
  have hu' : 0 ≤ Report.unit ν r := Real.sqrt_nonneg _
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left ht hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
