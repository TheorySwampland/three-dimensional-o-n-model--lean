module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Read
import Mathlib.Tactic.NormNum

/-! At fixed spatial level, the eighth moment of an independent slab is bounded uniformly over all its spacetime centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (Plane)
open Margin (slabTest)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology ENNReal

def slabObservation (i : Fin 2) (n k : ℕ) (t : ℝ) (y : Plane) (ω : Field 2) : ℝ :=
  ω (componentTest (N := 2) i (independentSlab n k t y))

private theorem independentSlab_move (n k : ℕ) (t : ℝ) (y : Plane) :
    independentSlab n k t y =
      (mixedKernel n k).compSubConstCLM ℝ (Reading.event.symm (t,Transfer.swap y)) := by
  let c := Reading.event.symm (t,Transfer.swap y)
  have hc : Reading.event c = (t,Transfer.swap y) := Reading.event.apply_symm_apply _
  have htime : c 0 = t := congrArg Prod.fst hc
  have hspace : Transfer.swap (Reading.event c).2 = y := by rw [hc,Transfer.swap_swap]
  have he := mixedKernel_translate n k c
  rw [htime,hspace] at he
  apply SchwartzMap.ext
  intro x
  have hx := DFunLike.congr_fun he x
  rw [SCV.translateSchwartz_apply] at hx
  change (mixedKernel n k (x + -c) : ℂ) = (independentSlab n k t y x : ℂ) at hx
  rw [SchwartzMap.compSubConstCLM_apply, sub_eq_add_neg]
  exact_mod_cast hx.symm

private theorem slabObservation_move (i : Fin 2) (n k : ℕ) (t : ℝ) (y : Plane) :
    slabObservation i n k t y =
      (fun ω : Field 2 => ω (componentTest (N := 2) i (mixedKernel n k))) ∘
        move (Reading.event.symm (t,Transfer.swap y)) := by
  funext ω
  unfold slabObservation
  rw [independentSlab_move]
  change _ = ω ((componentTest (N := 2) i (mixedKernel n k)).compSubConstCLM ℝ
    (Reading.event.symm (t,Transfer.swap y)))
  apply congrArg ω
  exact SchwartzMap.ext fun x => rfl

private theorem slabOrigin (n k : ℕ) :
    Probe.placed (slabTest n (Transfer.chartSmooth k 0) (Transfer.chartCompact k 0)) 0 =
      mixedKernel n k := by
  apply SchwartzMap.ext
  intro x
  rw [Probe.placed, SchwartzMap.compSubConstCLM_apply, Pi.single_zero, sub_zero]
  rfl

private theorem eighth_norm_eq (v : ℝ) : ‖v‖ ^ (8 : ℝ) = v^8 := by
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, ← abs_pow,
    abs_of_nonneg ((show Even (8 : ℕ) from by decide).pow_nonneg v)]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {Q : FieldLaw 2} {M : MomentFamily 2} {q : ℝ}

theorem independentSlab_eighth_bound (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0 : ℝ), line Q s ≤ line Q 1 * s ^ (-q)) (i : Fin 2) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n t y, MemLp (slabObservation i n k t y) 8 Q.toMeasure ∧
      eLpNorm (slabObservation i n k t y) 8 Q.toMeasure ≤ C := by
  obtain ⟨R,hR⟩ := Margin.PlaneWord.placed_square_bound hν hS ha hl hp hQ hm hq h₂ hy hd
    (fun _ : Fin 4 => i) (fun _ => 0) (fun _ => Transfer.chartSmooth k 0)
    (fun _ => Transfer.chartCompact k 0) (fun _ x => Margin.spatialWindow_nonneg k _)
  let B (n : ℕ) (ω : Field 2) := ω (componentTest (N := 2) i (mixedKernel n k))
  have hB (n : ℕ) : Integrable (fun ω => (B n ω)^8) Q.toMeasure ∧
      (∫ ω, (B n ω)^8 ∂Q.toMeasure) ≤ R := by
    simpa only [slabOrigin, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      show 4 * 2 = 8 by decide, B] using hR n
  have hmem (n : ℕ) : MemLp (B n) 8 Q.toMeasure := by
    refine (integrable_norm_rpow_iff (continuous_eval_const _).aestronglyMeasurable
      (by norm_num) (by norm_num)).mp ?_
    simpa only [ENNReal.toReal_ofNat, eighth_norm_eq] using (hB n).1
  refine ⟨ENNReal.ofReal (R ^ ((8 : ℝ)⁻¹)), ENNReal.ofReal_ne_top, fun n t y => ?_⟩
  let hshift := Recovery.Plane.stationary hν hS ha hl (Reading.event.symm (t,Transfer.swap y))
  rw [slabObservation_move, eLpNorm_comp_measurePreserving (hmem n).aestronglyMeasurable hshift]
  refine ⟨(hmem n).comp_measurePreserving hshift, ?_⟩
  rw [(hmem n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, eighth_norm_eq]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun ω => (show Even (8 : ℕ) from by decide).pow_nonneg (B n ω))
    (hB n).2 (by positivity))

theorem independentSlab_fourth_bound (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0 : ℝ), line Q s ≤ line Q 1 * s ^ (-q)) (i : Fin 2) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n t y, MemLp (slabObservation i n k t y) 4 Q.toMeasure ∧
      eLpNorm (slabObservation i n k t y) 4 Q.toMeasure ≤ C := by
  obtain ⟨C,hC,hb⟩ := independentSlab_eighth_bound hν hS ha hl hp hQ hm hq h₂ hy hd i k
  refine ⟨C,hC,fun n t y => ?_⟩
  have h := hb n t y
  exact ⟨h.1.mono_exponent (by norm_num),
    (eLpNorm_le_eLpNorm_of_exponent_le (show (4 : ℝ≥0∞) ≤ 8 by norm_num)).trans h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
