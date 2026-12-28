module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.CubicBump
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Point

/-! Support at the original mesh. The inner observation lies strictly
inside the conditioning cube. The outer one is unchanged by the Gibbs
update, including at the rounded radius. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

/-- Only this part of the inner support restriction is needed here. -/
def Dipole.Inside (H : Dipole) : Prop :=
  ∀ x, 1/16 < ‖x‖ → H.1 x = 0 ∧ H.2 x = 0

/-- Spatial condition on both outer windows, implied by time height
greater than ten. -/
def Dipole.Outside (A : Dipole) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → A.1 x = 0 ∧ A.2 x = 0

variable {S : LatticeFamily} {H A : Dipole} {r s : ℝ} {n : ℕ}

theorem Dipole.Inside.rotate (h : H.Inside) (γ : Cubic) : (H.rotate γ).Inside := by
  intro x hx
  exact h _ (hx.trans_eq (OrderedPhase.Rotation.cubic_norm γ x).symm)

theorem sample_congr (hS : IsRawField S) (z : UnitFn) (a : Spacing) (H : Dipole)
    {σ τ : SpinConfiguration 2} (he : ∀ x : Site, σ x ≠ τ x →
      H.1 (latticePoint a.val x) = 0 ∧ H.2 (latticePoint a.val x) = 0) :
    sample hS z a H σ = sample hS z a H τ := by
  have hleg (f : RealTest) (hf : ∀ x, σ x ≠ τ x → f (latticePoint a.val x) = 0) :
      magnetic ((z a).val • S a σ) f = magnetic ((z a).val • S a τ) f := by
    apply (hasSum_magnetic hS z a σ f).unique
    apply (hasSum_magnetic hS z a τ f).congr_fun
    intro x
    by_cases h : σ x = τ x
    · rw [h]
    · simp only [hf x h, mul_zero, Complex.ofReal_zero, zero_mul]
  simp only [sample, ContinuousMap.coe_mk, Dipole.read,
    hleg H.1 (fun x h => (he x h).1), hleg H.2 (fun x h => (he x h).2)]

theorem scaled_norm (hn : 0 < n) (hs : 0 < s) (x : Site) :
    ‖s⁻¹ • latticePoint (reciprocal n hn).val x‖ = ((n : ℝ)*s)⁻¹ * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    Decay.Flat.norm_latticePoint (reciprocal n hn).property.le, dist_zero_right,
    ← mul_assoc, mul_inv_rev]
  rfl

theorem outer_fill (hS : IsRawField S) (z : UnitFn) (hn : 0 < n) (G : ℝ → ℝ)
    (hA : A.Outside) (hs : 0 < s) (σ : SpinConfiguration 2)
    (η : Pattern 2 (box (⌊(n : ℝ)*s⌋₊ - 1))) :
    outer hS z (reciprocal n hn) G A s (fillRegion _ σ η) =
      outer hS z (reciprocal n hn) G A s σ := by
  rw [outer, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
  congr 1
  apply sample_congr
  intro x hx
  have hmem : x ∈ box (⌊(n : ℝ)*s⌋₊ - 1) := by
    by_contra h
    exact hx (by simp [fillRegion, h])
  have hsmall : ‖s⁻¹ • latticePoint (reciprocal n hn).val x‖ ≤ 1 := by
    rw [scaled_norm hn hs, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (mem_box_norm.mp (Cut.box_subset (Nat.sub_le _ _) hmem)).trans
      (Nat.floor_le (by positivity))
  obtain ⟨hu, hv⟩ := hA _ hsmall
  simp only [Dipole.scale, resize_apply _ hs, hu, hv, mul_zero, and_self]

/-- An inner window is contained in every resampled interior at a
larger physical radius. The fixed margin absorbs both roundings. -/
theorem inner_depends (ν : State) (hS : IsRawField S) (z : UnitFn) (hn : 3 ≤ n)
    (G : ℝ → ℝ) (hH : H.Inside) (hr : 1 ≤ r) (hs : r ≤ s) :
    DependsOn (inner ν hS z (reciprocal n (by omega)) G H r)
      (box (⌊(n : ℝ)*s⌋₊ - 1) : Set Site) := by
  intro σ τ he
  have hn₀ : 0 < n := by omega
  have hr₀ := zero_lt_one.trans_le hr
  have hns : 3 ≤ (n : ℝ)*s :=
    (show (3:ℝ) ≤ n by exact_mod_cast hn).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg n) (hr.trans hs))
  simp only [inner, ContinuousMap.smul_apply, ContinuousMap.sum_apply, center,
    ContinuousMap.sub_apply, ContinuousMap.const_apply]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => congrArg (· - _) ?_
  apply sample_congr
  intro x hx
  have hbig : 1/16 < ‖r⁻¹ • latticePoint (reciprocal n hn₀).val x‖ := by
    rw [scaled_norm hn₀ hr₀, lt_inv_mul_iff₀ (by positivity)]
    by_contra! hl
    refine hx (he x (mem_box_norm.mpr (hl.trans ?_)))
    have hfloor := Nat.lt_floor_add_one ((n:ℝ)*s)
    rw [Nat.cast_sub (Nat.le_floor (show ((1:ℕ) : ℝ) ≤ n*s by push_cast; linarith)), Nat.cast_one]
    linarith only [hfloor, hns, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  obtain ⟨hu, hv⟩ := hH.rotate γ _ hbig
  simp only [Dipole.scale, resize_apply _ hr₀, hu, hv, mul_zero, and_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
