module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! Compare two fixed-dose limits using only the original Ginibre
order. The temperatures need not agree at any finite length. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open StatisticalMechanics.PhaseDiagram.Threshold (free_twoPoint_mono)
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Stress (position)
open Reheat (profile kernel)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u w : ℕ → ℕ}
    {t q s Δ e : ℝ} {P Q V : FieldLaw 2} {X : Point 2}

/-- The dosage on the second mesh lies strictly on one side of
the rescaled dosage. The corresponding inequality on the kernels
is reversed. No moving-dose convergence is an input. -/
theorem Consistent.compare (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ht : 0 < t) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hq : 0 < q) (k : HeatedLimit ν S p (Unit.T ν) q w Q V)
    (hX : X ≠ 0) (hs : 0 < s) :
    (t*s^(3-e) < q → kernel V X ≤ s^(2*Δ) * profile P (s * radius X)) ∧
    (q < t*s^(3-e) → s^(2*Δ) * profile P (s * radius X) ≤ kernel V X) := by
  obtain ⟨v,hvp,hv,hvu⟩ := rescaled_integer h.strict.tendsto_atTop hs
  obtain ⟨hc,hb,_,hT'⟩ := hr.moving_units hν hp h.strict h.critical hd hs hvp hvu
  have hfield := hf.field hν hS hp hT hq k hv hvp hc
  let a (i : ℕ) := reciprocal (v i) (hvp i)
  have ha : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hv)
  let x (i : ℕ) := Collision.cell (a i) X
  have hx : Tendsto (fun i => position (a i) (x i)) atTop (𝓝 X) :=
    (tendsto_rounded _).comp (Ratio.tendsto_atBot_of_vanishing ha)
  have hβ := (Reheat.eventually_band hT hq.le hv).mono fun _ hi => Length.in_band hi
  have hβ' := (Reheat.eventually_band hT ht.le h.strict.tendsto_atTop).mono fun _ hi =>
    Length.in_band hi
  have hk := Reheat.tendsto_kernel hν hS hp ha hβ hfield hX hx
  have hP := rescaled_kernel hν hS hp h hT ht.le hs hvu hvp hb hX (x := x) hx
  rw [Reheat.kernel_radial hν hS hp h hT ht.le hz _ (smul_ne_zero hs.ne' hX),
    show radius (s • X) = s * radius X from OrderedPhase.Flat.radius_smul hs.le _] at hP
  have ha' (i : ℕ) :
      t * (Unit.T ν (v i) / Unit.T ν (u i)) ≤ q ↔
      temperature betaChi (Unit.T ν) (v i) q ≤ temperature betaChi (Unit.T ν) (u i) t := by
    rw [temperature,temperature,sub_le_sub_iff_left,div_le_div_iff₀ (Unit.T_pos hν (h.pos i))
      (Unit.T_pos hν (hvp i)),← mul_div_assoc,div_le_iff₀ (Unit.T_pos hν (h.pos i))]
  constructor
  · intro he
    refine le_of_tendsto_of_tendsto hk hP ?_
    filter_upwards [hβ,(hT'.const_mul t).eventually_le_const he] with i hi he'
    exact mul_le_mul_of_nonneg_left
      (free_twoPoint_mono hi.1.le ((ha' i).mp he') (x i)) (sq_nonneg _)
  · intro he
    refine le_of_tendsto_of_tendsto hP hk ?_
    filter_upwards [hβ',(hT'.const_mul t).eventually_const_lt he] with i hi he'
    exact mul_le_mul_of_nonneg_left
      (free_twoPoint_mono hi.1.le (le_of_not_ge (fun h' => he'.not_ge ((ha' i).mpr h'))) (x i))
      (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
