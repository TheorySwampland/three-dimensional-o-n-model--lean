module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Sharp.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step.Markov

/-! The horizontal transfer matrix elements are the half-space kernels
for time-zero words and their one-sided translates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Rotation
open Recovery.Plane
open Light.Plane (forward forward_pow timeTranslate)
open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

private theorem flat_reflect (w : Letters) (σ : SpinConfiguration 2) :
    (flat w).read (σ ∘ axisReflection 0 0) = (flat w).read σ := by
  apply (flat w).read_local
  intro p hp
  exact congrArg σ (Stiffness.Markov.mirror_level (flat_level w hp))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem shift_pair (hν : IsFreeBoundaryState betaChi ν) (v : Site) (hv : 0 ≤ v 0)
    (w z : Letters) :
    inner ℂ (mono ν w) ((forward hν ^ (v 0).toNat)
      (Cone.spatial hν (Spectrum.across 0 v) (by simp) (mono ν z))) =
      Spectrum.kernel ν (flat w) ((flat z).shift v hv) := by
  have hsplit : (Pi.single 0 (v 0) : Site) + Spectrum.across 0 v = v := Spectrum.split_site 0 v
  have hmove :
      timeTranslate hν (v 0) (Cone.spatial hν (Spectrum.across 0 v) (by simp) (mono ν z)).val =
        Cone.bulkTranslate hν v (mono ν z).val := by
    rw [← Cone.bulkTranslate_time, Cone.spatial_val, Cone.bulkTranslate_add, hsplit]
  have ht := Thermal.Bond.shift_preserves hν v
  have hright := (Cone.bulkTranslate_ae hν v (mono ν z).val).trans
    (ht.quasiMeasurePreserving.ae_eq_comp (mono_ae ν z))
  rw [forward_pow, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Int.toNat_of_nonneg hv,
    hmove, L2.inner_def, Spectrum.kernel, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [mono_ae ν w, hright] with σ hw hz
  have hs : shift v σ = QFTInfra.LatticeMaximalCorrelation.translate v σ := by
    funext p
    rfl
  rw [hw, hz, Function.comp_apply, RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul,
    flat_reflect, Spectrum.HalfWord.read_shift, hs]

theorem mono_pair (hν : IsFreeBoundaryState betaChi ν) (w z : Letters) :
    inner ℂ (mono ν w) (mono ν z) = Spectrum.kernel ν (flat w) (flat z) := by
  have hzero : Spectrum.across 0 (0 : Site) = 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [Spectrum.across, hi]
  simpa only [hzero, Cone.spatial_zero, Pi.zero_apply, Int.toNat_zero, pow_zero, one_apply_eq_self,
    Spectrum.HalfWord.shift_zero] using shift_pair hν 0 le_rfl w z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp
end
