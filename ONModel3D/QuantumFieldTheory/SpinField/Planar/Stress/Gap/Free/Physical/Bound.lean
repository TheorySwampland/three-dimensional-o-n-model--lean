module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Coefficient

/-! # Cauchy bounds with one inner spin and an arbitrary exterior word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {v w : Point 2} (F : Realization P Δ B)

variable {a : Fin m → Space} {i : Fin m}

theorem entry_inner (l : Fin m → Fin 2) (x y : P.carrier) (ha : Exterior i a)
    (hv : Good (a i).ofLp) :
    entry F l i x y a =
      ⟪vector F (pairRow F (l i) x hv),vector F (outerRow F l y ha)⟫_ℝ := by
  let r := pairRow F (l i) x hv
  let s := outerRow F l y ha
  have he : flip ∘ s.center = tail i a := funext fun _ => flip_involutive _
  have hd := joint r s
  rw [he] at hd
  rw [inner_vector,gram,he]
  refine source_eq F.joint F.readings.growing hd fun j => ?_
  change (F.source (Fin.append ![F.point x,F.spin (l i)] (letters F l i y) j)).X =
    (F.source (Fin.append ![F.point x,F.spin (l i)]
      (F.mirror ∘ F.mirror ∘ letters F l i y) j)).X
  cases j using Fin.addCases with
  | left j => rw [Fin.append_left,Fin.append_left]
  | right j =>
    rw [Fin.append_right,Fin.append_right]
    exact (double_mirror F _).symm

theorem bound_at (l : Fin m → Fin 2) (x y : P.carrier) (ha : Exterior i a)
    (hr : Motion.Admissible p₀ a) (hi : ‖a i‖ < 1) :
    |value F l x y a| ≤ coefficient F l i y a * ‖(sectionMap F (l i)).val x (a i).ofLp‖ := by
  have hv : Good (a i).ofLp := by
    refine ⟨fun h => hr.first i (congrArg point h),?_⟩
    rw [← norm_point]
    exact hi
  have hp := scale_pos Δ (inner_pole hv)
  let r := pairRow F (l i) x hv
  let s := outerRow F l y ha
  change |value F l x y a| ≤ coefficient F l i y a * ‖raw F (l i) x (a i).ofLp‖
  rw [value_split F l i x y hr,entry_inner F l x y ha hv,abs_mul,
    abs_of_nonneg (Motion.weights_nonneg ..),raw_good F _ x hv,norm_smul,
    Real.norm_eq_abs,abs_of_pos hp,coefficient,square_eq F l y ha,
    Real.sqrt_sq (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (vector F r) (vector F s))
    (Motion.weights_nonneg ..)).trans_eq ?_
  field_simp
  ring

theorem bound (c : Fin 2) (l : Fin m → Fin 2) (i : Fin m) (a : Fin m → Space)
    (x y : P.carrier) (ha : Function.Injective a) (hp : ∀ j, a j ≠ -p₀)
    (ho : ∀ j, j ≠ i → 1 < ‖a j‖) (hc : l i = c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b in 𝓝 a, Motion.Admissible p₀ b → ‖b i‖ < 1 →
      |value F l x y b| ≤ C * ‖(sectionMap F c).val x (b i).ofLp‖ := by
  subst c
  obtain ⟨C,hC,hb⟩ := coefficient_near F l y (exterior ha hp ho) hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,near_exterior ho] with b h h'
  intro hr hi
  exact (bound_at F l x y (h' hr) hr hi).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
