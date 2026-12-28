module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-!
# Axial normalization of a constant positive field

The reference unit is the square root of a single coordinate
correlation. Kernel convergence gives a strictly positive lower
bound in physical units. The magnetic row estimate controls the
box unit at the same mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m r : ℕ} {X : ℕ → Observable}


def axialSquare (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  spinMoment ν ![0,0] ![0, Pi.single 0 (R : ℤ)]

def axialUnit (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  (R : ℝ) ^ 3 * Real.sqrt (axialSquare ν R)

def dose (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (R : ℕ) (x : Site) : ℝ :=
  if x ∈ middle R then t / axialUnit ν R else 0

theorem axial_lower (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ R : ℕ in atTop,
      d ≤ (z (mesh R)).val ^ 2 * axialSquare ν R := by
  let y := axis (d := 2) 0
  let p (R : ℕ) : Site := Pi.single 0 (R : ℤ)
  have hy : y ≠ 0 := by
    intro he
    simpa [y, axis] using congrFun he 0
  have ht : Tendsto (fun R => position (mesh R) ∘ ![0, p R]) atTop
      (𝓝 (![0, y] : Config 2 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    funext i k
    fin_cases i
    · simp [position]
    · by_cases hk : k = 0
      · subst k
        simp [position, y, axis, p, mesh_val hR, hR.ne']
      · simp [position, y, axis, p, hk]
  have hg := spinKernelLimit_of_conformal hν hS h 2 ![0,0] ![0,y]
    (Matrix.injective_pair_iff_ne.mpr hy.symm) mesh mesh_vanishing
    (fun R => ![0, p R]) ht
  have hp : 0 < K 2 ![0,0] ![0,y] := by
    erw [h.normalization _ _ _ _ hy.symm, ite_eq_left rfl]
    exact Real.rpow_pos_of_pos (Geometry.radius_pos (sub_ne_zero.mpr hy.symm)) _
  obtain ⟨d, hd, hd'⟩ := exists_between hp
  exact ⟨d, hd, hg.eventually_const_le hd'⟩

theorem box_upper (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ R : ℕ in atTop,
      (z (mesh R)).val ^ 2 * boxSum ν R ≤ L * (R : ℝ)^3 := by
  obtain ⟨L, hL, hl⟩ := SmallWindow.magnetic_row_bound hν hS h
    (show 2 * Δ < 2 by linarith only [h.upper]) (by norm_num) 1
  have hm : Tendsto mesh atTop atBot := tendsto_atBot.mpr fun a => by
    have he : ∀ᶠ R : ℕ in atTop, (mesh R).val ≤ a.val :=
      mesh_vanishing.eventually_le_const (show 0 < a.val from a.property)
    exact he
  refine ⟨L, hL, ?_⟩
  filter_upwards [hm.eventually hl, eventually_gt_atTop 0] with R hR hr
  have hr' : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hrp : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have he := hR 1 0 0 (box R) (by rw [mesh_val hr]; exact inv_le_one_of_one_le₀ hr') le_rfl
    (fun i hi => by
      rw [sub_zero, one_mul, mesh_val hr, inv_mul_le_iff₀ hrp, mul_one]
      exact mem_box_norm.mp hi)
  simp only [sub_zero, ← Finset.mul_sum, Real.one_rpow, mul_one, mesh_val hr, inv_pow,
    inv_mul_le_iff₀ (pow_pos hrp 3), mul_comm ((R : ℝ)^3) L] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
