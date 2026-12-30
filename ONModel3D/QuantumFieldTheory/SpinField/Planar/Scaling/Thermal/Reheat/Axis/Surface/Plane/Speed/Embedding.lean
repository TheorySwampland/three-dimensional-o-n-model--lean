module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Sharp.Line
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Sharp.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Sharp.Embedding

/-! Realize the actual time-zero space isometrically inside any
half-word layer of the same row law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed

open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open Equator.Loop.Time.Lower
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open Sharp (mono mono_ae flat flat_reflect Letters eq_of_total reverse_inner_eq)
open UniqueCFT.GNS.Spectrum.Wick (SameGram Total)

variable (β : Band) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem shift_pair (v : Site) (hv : 0 ≤ v 0)
    (w z : Letters) :
    inner ℂ (mono (XY.freeState β) w) ((forward β ^ (v 0).toNat)
      (Cone.spatial β (Spectrum.across 0 v) (by simp) (mono (XY.freeState β) z))) =
      Spectrum.kernel (XY.freeState β) (flat w) ((flat z).shift v hv) := by
  have hsplit : (Pi.single 0 (v 0) : Site) + Spectrum.across 0 v = v := Spectrum.split_site 0 v
  have hmove :
      timeTranslate β (v 0) (Cone.spatial β (Spectrum.across 0 v) (by simp) (mono (XY.freeState β) z)).val =
        Cone.bulkTranslate β v (mono (XY.freeState β) z).val := by
    rw [← Cone.bulkTranslate_time, Cone.spatial_val, Cone.bulkTranslate_add, hsplit]
  have ht := shift_preserves β v
  have hright := (Cone.bulkTranslate_ae β v (mono (XY.freeState β) z).val).trans
    (ht.quasiMeasurePreserving.ae_eq_comp (mono_ae (XY.freeState β) z))
  rw [forward_pow, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Int.toNat_of_nonneg hv,
    hmove, L2.inner_def, Spectrum.kernel, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [mono_ae (XY.freeState β) w, hright] with σ hw hz
  have hs : shift v σ = QFTInfra.LatticeMaximalCorrelation.translate v σ := by
    funext p
    rfl
  rw [hw, hz, Function.comp_apply, RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul,
    flat_reflect, Spectrum.HalfWord.read_shift, hs]

theorem mono_pair (w z : Letters) :
    inner ℂ (mono (XY.freeState β) w) (mono (XY.freeState β) z) = Spectrum.kernel (XY.freeState β) (flat w) (flat z) := by
  have hzero : Spectrum.across 0 (0 : Site) = 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [Spectrum.across, hi]
  simpa only [hzero, Cone.spatial_zero, Pi.zero_apply, Int.toNat_zero, pow_zero, one_apply_eq_self,
    Spectrum.HalfWord.shift_zero] using shift_pair β 0 le_rfl w z
theorem embedding
    (hd : Dense (Submodule.span ℂ (Set.range (mono (XY.freeState β))) : Set (Whole β)))
    (L : Spectrum.Layer (XY.freeState β) 0 H) :
    ∃ J : Whole β →ₗᵢ[ℂ] H, ∀ (v : Site), 0 ≤ v 0 → ∀ x y : Whole β,
      inner ℂ (J x) (L.step v (J y)) = inner ℂ x
        ((forward β ^ (v 0).toNat) (Cone.spatial β (Spectrum.across 0 v) (by simp) y)) := by
  have hg : SameGram (mono (XY.freeState β)) (fun w => L.V (flat w)) := by
    intro w z
    exact (L.pair (flat w) (flat z)).trans (mono_pair β w z).symm
  let J := hg.isometry hd
  have hJ (w : Letters) : J (mono (XY.freeState β) w) = L.V (flat w) := hg.isometry_apply hd w
  refine ⟨J, fun v hv x y => ?_⟩
  let A := forward β ^ (v 0).toNat * Cone.spatial β (Spectrum.across 0 v) (by simp)
  let B := L.step v
  have hbase (w z : Letters) :
      inner ℂ (J (mono (XY.freeState β) w)) (B (J (mono (XY.freeState β) z))) = inner ℂ (mono (XY.freeState β) w) (A (mono (XY.freeState β) z)) := by
    change inner ℂ (J (mono (XY.freeState β) w)) (L.step v (J (mono (XY.freeState β) z))) = inner ℂ (mono (XY.freeState β) w) (A (mono (XY.freeState β) z))
    rw [hJ w, hJ z, L.step_apply v hv, L.pair]
    exact (shift_pair β v hv w z).symm
  have hleft (z : Letters) :
      inner ℂ (J x) (B (J (mono (XY.freeState β) z))) = inner ℂ x (A (mono (XY.freeState β) z)) := by
    let F := (innerSL ℂ (B (J (mono (XY.freeState β) z)))).comp J.toContinuousLinearMap
    let G := innerSL ℂ (A (mono (XY.freeState β) z))
    have he (w : Letters) : F (mono (XY.freeState β) w) = G (mono (XY.freeState β) w) := by
      change inner ℂ (B (J (mono (XY.freeState β) z))) (J (mono (XY.freeState β) w)) = inner ℂ (A (mono (XY.freeState β) z)) (mono (XY.freeState β) w)
      exact reverse_inner_eq (hbase w z)
    have hx : inner ℂ (B (J (mono (XY.freeState β) z))) (J x) = inner ℂ (A (mono (XY.freeState β) z)) x :=
      eq_of_total hd F G he x
    exact reverse_inner_eq hx
  exact eq_of_total hd
    ((innerSL ℂ (J x)).comp (B.comp J.toContinuousLinearMap)) ((innerSL ℂ x).comp A) hleft y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed
end
