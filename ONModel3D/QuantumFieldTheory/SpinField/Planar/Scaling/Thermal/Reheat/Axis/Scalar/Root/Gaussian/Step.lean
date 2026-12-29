module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh

/-! First fix the physical report mesh and let the lattice become
fine. Adding the report index to the integer radius puts consecutive
dyadic fractions in the existing adjacent-net construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

local notation "Ω" => SpinConfiguration 2

def level (a : Spacing) (j : ℕ) := meshRadius a + j

def fraction (j : ℕ) := ((2:ℝ)^j)⁻¹

def schedule (a : Spacing) (m : ℕ) := fraction (m - meshRadius a)

def span (a : Spacing) (j : ℕ) := (level a j : ℝ) * fraction j

theorem fraction_pos (j : ℕ) : 0 < fraction j := by unfold fraction; positivity

theorem fraction_le (j : ℕ) : fraction j ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem fraction_succ (j : ℕ) : fraction (j+1) = fraction j / 2 := by
  rw [fraction,fraction,pow_succ,mul_inv,div_eq_mul_inv]

theorem level_pos (a : Spacing) (j : ℕ) : 0 < level a j :=
  (meshRadius_pos a).trans_le (Nat.le_add_right _ _)

theorem schedule_at (a : Spacing) (j : ℕ) : schedule a (level a j) = fraction j := by
  simp [schedule,level]

theorem length_at (a : Spacing) (j : ℕ) : length (schedule a) (level a j) = span a j := by
  rw [length,schedule_at,span]

theorem adjacent (a : Spacing) (j : ℕ) :
    Adjacent (schedule a) (level a j) (level a (j+1)) := by
  have hm : level a (j+1) = level a j + 1 := (Nat.add_assoc _ _ _).symm
  have hn := level_pos a j
  have hf := fraction_pos j
  refine ⟨hn,by omega,by omega,?_,?_,?_,?_⟩ <;> simp only [schedule_at,fraction_succ]
  · positivity
  · exact fraction_le j
  · linarith only [hf]
  · linarith

theorem span_pos (a : Spacing) (j : ℕ) : 0 < span a j :=
  mul_pos (Nat.cast_pos.mpr (level_pos a j)) (fraction_pos j)

variable {a : ℕ → Spacing}

theorem span_large (ha : Vanishing a) (j : ℕ) :
    Tendsto (fun k => span (a k) j) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun _ => Nat.le_add_right _ j)
    (meshRadius_tendsto ha))).atTop_mul_const (fraction_pos j)

theorem span_physical (ha : Vanishing a) (j : ℕ) :
    Tendsto (fun k => (a k).val * span (a k) j) atTop (𝓝 (fraction j)) := by
  have hd : Tendsto (fun k => (a k).val⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ha,Eventually.of_forall fun k => (a k).property⟩)
  have ht := ((tendsto_nat_floor_div_atTop.comp hd).add (ha.mul_const (j:ℝ))).mul_const
    (fraction j)
  rw [zero_mul,add_zero,one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [Tendsto.eventually_le_const zero_lt_one ha] with k hk
  change ((⌊(a k).val⁻¹⌋₊ : ℝ) / (a k).val⁻¹ + (a k).val * (j:ℝ)) * fraction j = _
  rw [span,level,meshRadius_eq_floor hk,Nat.cast_add,div_inv_eq_mul]
  ring

variable (d : Design)

def trim (j : ℕ) := depth d.A (fraction j)

def step (b : Length.Band) (a : Spacing) (j : ℕ) := d.root b (span a j) (d.trim j)

theorem trim_one (j : ℕ) : 1 ≤ d.trim j := depth_one d.hA (fraction_pos _) (fraction_le _)

theorem step_test (b : Length.Band) (a : Spacing) (j : ℕ) (i t : Fin 3) :
    Contact.ScalarTest (box (Grid.Net.reach (span a j) (d.trim j))) (d.step b a j i t) :=
  d.root_test b (span_pos a j) (d.trim_one j) i t

def stepPrice (j : ℕ) := d.cost 4 * (2 * (fraction j)⁻¹)^3 * d.trim j ^ 24

theorem stepPrice_pos (j : ℕ) : 0 < d.stepPrice j := by
  unfold stepPrice
  have hc := d.cost_pos 4
  have hf := fraction_pos j
  have ht := d.trim_one j
  positivity

theorem step_bound (ha : Vanishing a) (j : ℕ) :
    ∀ᶠ k in atTop, ∀ b i t,
      lpNorm (d.step b (a k) j i t) 4 (XY.freeState b).toMeasure ≤
        (a k).val ^ 3 * d.stepPrice j := by
  filter_upwards [(span_large ha j).eventually_ge_atTop 4] with k hk b i t
  have he := d.root_lp b hk (d.trim_one j) (by decide : 1 ≤ 4) i t
  have hl : (span (a k) j)⁻¹ ≤ (a k).val * (2 * (fraction j)⁻¹) := by
    rw [span,mul_inv,← mul_assoc,mul_comm (a k).val]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (fraction_pos _).le)
    exact (inv_anti₀ (Nat.cast_pos.mpr (meshRadius_pos _)) (Nat.cast_le.mpr
      (Nat.le_add_right _ j))).trans (inv_meshRadius_le (a k))
  have h' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr (span_pos _ _).le) hl 3) (d.cost_pos 4).le
  refine he.trans ((mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ d.trim j ^ 24)).trans_eq ?_)
  unfold stepPrice
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
