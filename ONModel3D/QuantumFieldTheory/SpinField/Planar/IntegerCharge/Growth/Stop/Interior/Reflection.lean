module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Harmonic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Volume
import MaximalCorrelation.TwoBlock

/-! The deep term away from the source axis in large-charge/foldcharge.md.
Reflect halfway between the sources and the mark in a transverse coordinate.
Both reflected displacements have transverse size h, so monotonicity
bounds the second harmonic by its value at l whenever l ≤ h. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior

open NonGaussian ProbabilityTheory
open Bridge (fourPoint fourPoint_swap)
open Residence (harmonic harmonic_local covariance_harmonic)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

variable {ν : State}

/-- Reflection Cauchy–Schwarz for two pairs of equal-sign labels. -/
private theorem across (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) {k : ℤ}
    {p q u v : Site} (hp : k ≤ 2*p i) (hq : k ≤ 2*q i)
    (hu : 2*u i ≤ k) (hv : 2*v i ≤ k) :
    let m := (Normal.axis i).mirror k
    fourPoint ν p q u v ^ 2 ≤ fourPoint ν p q (m p) (m q) * fourPoint ν u v (m u) (m v) := by
  let n := Normal.axis i
  have hr := (Threshold.reflected hν).1
  have hf : ({p,q} : Set Site) ⊆ {z | k ≤ n.ht z} := by
    rintro z (rfl | (rfl : z = q))
    · exact hp
    · exact hq
  have hg : Set.MapsTo (n.mirror k) ({u,v} : Set Site) {z | k ≤ n.ht z} := by
    intro z hz
    change k ≤ n.ht (n.mirror k z)
    rw [n.ht_mirror]
    have ht : n.ht z ≤ k := by
      rcases hz with (rfl | (rfl : z = v))
      · exact hu
      · exact hv
    omega
  have h := (n.mirror_positive hr k).covariance_sq_le_of_opposite
    (n.mirror_preserving hr k) (n.mirror_involutive k)
    (Set.finite_singleton q |>.insert p) hf (Set.finite_singleton v |>.insert u) hg
    (harmonic_local ν p q) (harmonic_local ν u v)
  change covariance (harmonic p q) (harmonic u v) ν.toMeasure ^ 2 ≤
    covariance (harmonic p q) (harmonic (n.mirror k p) (n.mirror k q)) ν.toMeasure *
    covariance (harmonic u v) (harmonic (n.mirror k u) (n.mirror k v)) ν.toMeasure at h
  simp only [covariance_harmonic hν,n] at h
  dsimp only
  linarith only [h]

private theorem source_bound (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (k : ℤ)
    (b : Site) (hb : b i = 0) :
    let m := (Normal.axis i).mirror k
    fourPoint ν 0 b (m 0) (m b) ≤ 2 * Threshold.axial ν k.natAbs ^ 2 := by
  intro m
  have h : 0 ≤ Bridge.deficit ν 0 b (m 0) (m b) := by
    rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
    exact Bridge.deficit_nonneg Threshold.betaChi_pos.le _ _ _ _
  have he {p q : Site} (hp : p i = 0) (hq : q i = 0) :
      twoPoint ν (m p - q) ≤ Threshold.axial ν k.natAbs := by
    refine (Threshold.twoPoint_le_axial hν _ i).trans_eq ?_
    simp only [m,Pi.sub_apply,Normal.axis_mirror,axisReflection,Function.update_self,hp,hq,sub_zero]
  have h₀ : (0 : Site) i = 0 := rfl
  have hn := Threshold.axial_nonneg hν k.natAbs
  unfold Bridge.deficit at h
  refine (sub_nonneg.mp h).trans ?_
  rw [two_mul,sq]
  exact add_le_add
    (mul_le_mul (he h₀ h₀) (he hb hb) (Threshold.twoPoint_nonneg hν _) hn)
    (mul_le_mul (he hb h₀) (he h₀ hb) (Threshold.twoPoint_nonneg hν _) hn)

/-- The sink has zero transverse coordinates, just as the source does. -/
theorem reflection (hν : IsFreeBoundaryState betaChi ν) : Reflection ν := by
  intro R _ l _ _ y _ hl
  obtain ⟨i,hi,hy⟩ : ∃ i : Fin 3, i ≠ 0 ∧ transverse y = (y i).natAbs := by
    rcases le_total (y 1).natAbs (y 2).natAbs with h|h
    · exact ⟨2,by decide,max_eq_right h⟩
    · exact ⟨1,by decide,max_eq_left h⟩
  let b := sink R
  let m := (Normal.axis i).mirror (y i)
  have hb : b i = 0 := Pi.single_eq_of_ne hi _
  have h₀ : (0 : Site) i = 0 := rfl
  have hcs : fourPoint ν 0 b y y ^ 2 ≤
      fourPoint ν 0 b (m 0) (m b) * fourPoint ν y y (m y) (m y) := by
    rcases le_total (y i) 0 with h|h
    · exact across hν i (k := y i) (by omega) (by omega) (by omega) (by omega)
    · rw [fourPoint_swap ν 0 b y y,mul_comm]
      exact across hν i (k := y i) (by omega) (by omega) (by omega) (by omega)
  rw [ResidencePower.fourPoint_kernel hν] at hcs
  have hk : NonGaussian.Charge.kernel ν (y - m y) ≤ NonGaussian.Charge.axial ν l := by
    refine (NonGaussian.Charge.kernel_le_axial hν _ i).trans
      (NonGaussian.Charge.axial_antitone hν ?_)
    rw [hy] at hl
    simpa only [m,Pi.sub_apply,Normal.axis_mirror,axisReflection,Function.update_self,
      sub_self,sub_zero] using hl.le
  have hn := NonGaussian.Charge.axial_nonneg hν l
  have hg := Threshold.axial_nonneg hν (transverse y)
  have hAmp := Qualification.amplitude_pos hν l
  apply le_of_sq_le_sq _ (by positivity)
  rw [visit,hy,Qualification.amplitude,mul_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (by norm_num)]
  refine hcs.trans ((mul_le_mul (source_bound hν i (y i) b hb) hk
    (NonGaussian.Charge.kernel_nonneg hν _) (by positivity)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior
