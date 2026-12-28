module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Mesh
import IsingI.Dilation
import Mathlib.Tactic.FieldSimp
import UniqueCFT.Limit.Transport

/-! Comparing the two observations on the same spin configuration
controls the error in the wall test when a real spacing is rounded
up to the closest reciprocal integer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {hS : IsRawField S}
    {f : RealTest} {a u : ℕ → Spacing} (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
include hν hf ha hl

theorem read_above (hS : IsRawField S) (hle : ∀ i, 1 ≤ (u i).val)
    (hu : Tendsto (fun i => (u i).val) atTop (𝓝 1)) (F : Test) :
    Tendsto (fun i => ‖read ν hS f (Dilation.mesh (u i) (a i)) F -
      read ν hS f (a i) F‖) atTop (𝓝 0) := by
  let b i := Dilation.mesh (u i) (a i)
  let z := probeUnit ν S f
  let c i := (z (b i)).val / (z (a i)).val * (u i).val ^ 3
  have hb : Vanishing b := Equator.Orbit.mesh_vanishing ha hu
  have hc : Tendsto c atTop (𝓝 1) := by
    have ht := ((Equator.Orbit.above hν hS hf ha hl hle hu).2.inv₀ one_ne_zero).mul (hu.pow 3)
    rw [inv_one,one_pow,one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [(NonGaussian.Ratio.tendsto_atBot_of_vanishing ha).eventually (probe_pos hν hS hf),
      (NonGaussian.Ratio.tendsto_atBot_of_vanishing hb).eventually (probe_pos hν hS hf)] with i hi hj
    change (probeNorm ν S f (b i) / probeNorm ν S f (a i))⁻¹ * (u i).val ^ 3 =
      (z (b i)).val / (z (a i)).val * _
    simp only [z,probeUnit,dite_eq_left hi,dite_eq_left hj,inv_div']
  let L (i : ℕ) : RealTest →L[ℝ] RealTest :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Dilation.space (u i))
  let I := ContinuousLinearMap.id ℝ RealTest
  have ht : Tendsto L atTop (𝓝 I) :=
    IsingI.tendsto_dilateTest (fun i => (u i).property) hle hu
  let B := insert I (Set.range L)
  let v (i : ℕ) : ↥B := ⟨L i,Set.mem_insert_of_mem _ (Set.mem_range_self _)⟩
  let s : ↥B := ⟨I,Set.mem_insert _ _⟩
  have hv : Tendsto v atTop (𝓝 s) := tendsto_subtype_rng.mpr ht
  let T (ω : Field 2) (b : ↥B) : Field 2 :=
    assemble (fun i => (component i ω).comp b.val)
  have hT : Continuous (Function.uncurry T) := by
    have hB : Bornology.IsVonNBounded ℝ B := ht.isCompact_insert_range.isVonNBounded ℝ
    apply (continuous_assemble 2).comp
    exact continuous_pi fun i => (UniqueCFT.continuous_field_comp_bounded hB).comp
      (((component i).continuous.comp continuous_fst).prodMk continuous_snd)
  let D := fun (ω : Field 2) (p : ℝ × ↥B) => p.1 • T ω p.2
  have hd : Continuous (Function.uncurry D) :=
    (continuous_fst.comp continuous_snd).smul
      (hT.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have he (ω : Field 2) : D ω (1,s) = ω := (one_smul ℝ (T ω s)).trans (assemble_component ω)
  refine change_limit hS hl (hc.prodMk_nhds hv) D hd he F (fun i => sample ν hS f (b i) F) ?_
  intro i σ
  have hi (ω : Field 2) : T ω (v i) = ω.comp (Dilation.pull (u i)) :=
    assemble_component (ω.comp (Dilation.pull (u i)))
  change F ((z (b i)).val • S (b i) σ) = F (c i • T ((z (a i)).val • S (a i) σ) (v i))
  rw [hi]
  apply congrArg F
  apply ContinuousLinearMap.ext
  intro g
  change (z (b i)).val * S (Dilation.mesh (u i) (a i)) σ g =
    c i * ((z (a i)).val * S (a i) σ (Dilation.pull (u i) g))
  rw [Dilation.raw hS]
  unfold c
  have hp : 0 < (z (a i)).val := (z (a i)).property
  field_simp

theorem read_rounded (hS : IsRawField S) (F : Test) :
    Tendsto (fun i => ‖read ν hS f (reciprocal (meshRadius (a i)) (meshRadius_pos _)) F -
      read ν hS f (a i) F‖) atTop (𝓝 0) := by
  let r i := (meshRadius (a i) : ℝ)⁻¹ / (a i).val
  have hr : Tendsto r atTop (𝓝 1) := by
    have hd : Tendsto (fun i => (a i).val⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨ha,Eventually.of_forall fun i => (a i).property⟩)
    have ht := (tendsto_nat_floor_div_atTop.comp hd).inv₀ one_ne_zero
    rw [inv_one] at ht
    refine ht.congr' ?_
    filter_upwards [ha.eventually_le_const zero_lt_one] with i hi
    change ((⌊(a i).val⁻¹⌋₊ : ℝ) / (a i).val⁻¹)⁻¹ =
      (meshRadius (a i) : ℝ)⁻¹ / (a i).val
    rw [meshRadius_eq_floor hi,inv_div,div_eq_mul_inv,div_eq_mul_inv,mul_comm]
  let w (i : ℕ) : Spacing := ⟨max 1 (r i),zero_lt_one.trans_le (le_max_left _ _)⟩
  have hw : Tendsto (fun i => (w i).val) atTop (𝓝 1) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (1:ℝ))).max hr
  refine (read_above hν hf ha hl hS (u := w) (fun _ => le_max_left _ _) hw F).congr' ?_
  filter_upwards [ha.eventually_le_const zero_lt_one] with i hi
  have he : 1 ≤ r i := by
    apply (one_le_div (a i).property).mpr
    rw [← one_div]
    exact (le_div_iff₀' (Nat.cast_pos.mpr (meshRadius_pos _))).mpr (meshRadius_mul_le_one hi)
  have hb : Dilation.mesh (w i) (a i) = reciprocal (meshRadius (a i)) (meshRadius_pos _) := by
    apply Subtype.ext
    change max 1 (r i) * (a i).val = _
    rw [max_eq_right he]
    exact div_mul_cancel₀ _ (a i).property.ne'
  rw [hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
