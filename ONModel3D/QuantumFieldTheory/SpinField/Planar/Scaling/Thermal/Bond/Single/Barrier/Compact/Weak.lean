module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Lower
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Weak magnetic readings of bounded lattice vectors along an ultrafilter.
All comparisons are with ordinary bounded continuous field tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
    {x : ℕ → Vector ν} {v : Magnetic Q} {K : ℝ}

def Weak (hS : IsRawField S) (f : RealTest) (hu : ∀ i, 0 < u i) (l : Filter ℕ)
    (x : ℕ → Vector ν) (v : Magnetic Q) : Prop :=
  ∀ Y : Test, Tendsto (fun i => ⟪x i, read ν hS f (reciprocal (u i) (hu i)) Y⟫_ℝ)
    l (𝓝 ⟪v,probe Q Y⟫_ℝ)

private theorem scalar {l : Ultrafilter ℕ} {w : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ i in l, |w i| ≤ B) :
    Tendsto w (l : Filter ℕ) (𝓝 (limUnder (l : Filter ℕ) w)) := by
  have hm : Set.Icc (-B) B ∈ l.map w := Ultrafilter.mem_map.mpr (h.mono fun _ hi => abs_le.mp hi)
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨a,ha⟩

private theorem realize (Q : FieldLaw 2) (L : Test →ₗ[ℝ] ℝ)
    (hK : 0 ≤ K) (h : ∀ Y, ‖L Y‖ ≤ K * ‖probe Q Y‖) :
    ∃ v : Magnetic Q, ‖v‖ ≤ K ∧ ∀ Y, ⟪v,probe Q Y⟫_ℝ = L Y := by
  let P := (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ : Test →L[ℝ] Magnetic Q).toLinearMap
  have hk : LinearMap.ker P ≤ LinearMap.ker L := by
    intro Y hY
    have hz : probe Q Y = 0 := LinearMap.mem_ker.mp hY
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp (by simpa only [hz,norm_zero,mul_zero] using h Y))
  let g : LinearMap.range P →ₗ[ℝ] ℝ :=
    ((LinearMap.ker P).liftQ L hk).comp P.quotKerEquivRange.symm.toLinearMap
  have he (Y : Test) (hp : P Y ∈ LinearMap.range P) : g ⟨P Y,hp⟩ = L Y := by
    change (LinearMap.ker P).liftQ L hk (P.quotKerEquivRange.symm ⟨P Y,hp⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,Submodule.liftQ_apply]
  have hb (y : LinearMap.range P) : ‖g y‖ ≤ K * ‖y‖ := by
    rcases y with ⟨z,⟨Y,rfl⟩⟩
    exact (congrArg norm (he Y (LinearMap.mem_range_self P Y))).trans_le (h Y)
  obtain ⟨φ,hφ,hφ'⟩ := exists_extension_norm_eq (LinearMap.range P) (g.mkContinuous K hb)
  refine ⟨(InnerProductSpace.toDual ℝ (Magnetic Q)).symm φ, ?_, fun Y => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,hφ']
    exact g.mkContinuous_norm_le hK hb
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hφ ⟨_,LinearMap.mem_range_self P Y⟩).trans (he Y _)

theorem weak (hS : IsRawField S)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    {l : Ultrafilter ℕ} (hk : (l : Filter ℕ) ≤ atTop) (hK : 0 ≤ K)
    (hx : ∀ᶠ i in l, ‖x i‖ ≤ K) :
    ∃ v : Magnetic Q, ‖v‖ ≤ K ∧ Weak hS f hu l x v := by
  let a (i) := reciprocal (u i) (hu i)
  let g (i) := read ν hS f (a i)
  let L (Y : Test) := limUnder (l : Filter ℕ) (fun i => ⟪x i,g i Y⟫_ℝ)
  have ht (Y : Test) : Tendsto (fun i => ‖g i Y‖) (l : Filter ℕ) (𝓝 ‖probe Q Y‖) :=
    ((strong_read hS f hu ν Q Y).norm hl).mono_left hk
  have hs (Y : Test) : Tendsto (fun i => ⟪x i,g i Y⟫_ℝ) (l : Filter ℕ) (𝓝 (L Y)) := by
    refine scalar (B := K * (‖probe Q Y‖ + 1)) ?_
    filter_upwards [hx, (ht Y).eventually_le_const (lt_add_one _)] with i hi hj
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul hi hj (norm_nonneg _) hK)
  let T : Test →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := fun F G => tendsto_nhds_unique (hs (F+G)) (((hs F).add (hs G)).congr fun i => by
      have he : g i (F+G) = g i F + g i G :=
        map_add (ContinuousMap.toLp 2 ν.toMeasure ℝ) (sample ν hS f (a i) F) (sample ν hS f (a i) G)
      rw [he,inner_add_right])
    map_smul' := fun c F => tendsto_nhds_unique (hs (c • F)) (((hs F).const_mul c).congr fun i => by
      have he : g i (c • F) = c • g i F :=
        map_smul (ContinuousMap.toLp 2 ν.toMeasure ℝ) c (sample ν hS f (a i) F)
      rw [he,real_inner_smul_right]) }
  have hb (Y : Test) : ‖T Y‖ ≤ K * ‖probe Q Y‖ := by
    rw [Real.norm_eq_abs]
    refine le_of_tendsto_of_tendsto (hs Y).abs ((ht Y).const_mul K) ?_
    filter_upwards [hx] with i hi
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  obtain ⟨w,hw,he⟩ := realize Q T hK hb
  exact ⟨w,hw,fun Y => by rw [he]; exact hs Y⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact
end
