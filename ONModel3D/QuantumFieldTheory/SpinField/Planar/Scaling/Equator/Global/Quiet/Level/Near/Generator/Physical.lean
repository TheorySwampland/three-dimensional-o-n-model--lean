module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Generator.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Generator.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Disk.Source
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Ring

/-! The skew of a radial source can be read entirely on the
magnetic plane. Only Lipschitz continuity of the two heat orbits
and the scalar right derivatives at zero are needed there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Generator

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction NonGaussian
open Loop.Time
open Light.Plane (nested_le Hilbert origin_norm)
open Rigid.Special.Axis
open Rigid.Special.Axis.Dilation (Space power unit along)
open UniqueCFT.Diamond.Domain (energy)
open UniqueCFT.Geometry.Wedge (Motion)
open Thermal.Dose.Transport.Physical (heat_time disc_disk disk disk_standard)
open Planar.Recovery.Plane (Realization stationary mirror_preserving space common)
open Planar.Recovery.Plane.Embedding (j j_heat translation)
open Sphere (calibrate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Sector (DiskLaw)
open MirrorCap.Shift (tick)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {x : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ : ℝ}
    (r : Realization ρ ν.toMeasure Q x X (fun n => Planar.Recovery.Strong.Mesh.field S
      (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hw : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hw ht he
local notation "R" => Planar.Recovery.Plane.Cone.Physical.translation hν hw (ht.mono_left hu)
local notation "V₀" => nested_le U hw
local notation "τ" => ht.mono_left hu
local notation "J" => j r hν hS ha hl hn hu V₀ ht he

structure Heat (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (ξ : space Q) (P : ℝ) : Prop where
  bound : ∃ C : ℝ, ∀ s ∈ Ioc (0:ℝ) 1, ‖translation hν hS ha hl (tick s) ξ - ξ‖ ≤ C*s
  derivative : HasDerivWithinAt (fun s : ℝ => if s = 0 then ‖ξ‖^2 else
    (⟪ξ,translation hν hS ha hl (tick s) ξ⟫_ℂ).re) (-P) (Ici 0) 0

theorem heat {V : ℝ → Motion (Hilbert hν V₀ τ)} (S₀ : Space G R V)
    {ξ : space Q} {P : ℝ} (hξ : Heat hν hS ha hl ξ P) :
    J ξ ∈ (along R unit).generatorDomain ∧ Rigid.Special.Axis.Dilation.power R unit (J ξ) = P := by
  have h := S₀.clock_continues
  have heq {s : ℝ} (hs : 0 < s) :
      h.heat.T s (J ξ) = J (translation hν hS ha hl (tick s) ξ) :=
    (heat_time hν hS ha hl hn hu hw ht he S₀ hs.le _).trans (j_heat r hν hS ha hl hn hu V₀ ht he hs ξ)
  obtain ⟨C,hC⟩ := hξ.bound
  have hm : J ξ ∈ (along R unit).generatorDomain := by
    refine MirrorCap.Clock.domain h (C := C) (fun s hs => ?_)
    rw [heq hs.1,← map_sub,LinearIsometry.norm_map]
    exact hC s hs
  refine ⟨hm,?_⟩
  have hd₁ := h.heat.derivative _ hm 0 self_mem_Ici
  have hd₂ := HasDerivWithinAt.inner ℂ ((hasDerivAt_const (0:ℝ) (J ξ)).hasDerivWithinAt) hd₁
  have hd₃ : HasDerivWithinAt (fun s => (⟪J ξ,h.heat.T s (J ξ)⟫_ℂ).re)
      (-(Rigid.Special.Axis.Dilation.power R unit (J ξ))) (Ici 0) 0 := by
    simpa only [Function.comp_def,Complex.reCLM_apply,h.heat.zero,inner_neg_right,
      inner_zero_left,add_zero,Complex.neg_re,Rigid.Special.Axis.Dilation.power] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hd₂
  have hd₄ : HasDerivWithinAt (fun s => (⟪J ξ,h.heat.T s (J ξ)⟫_ℂ).re)
      (-P) (Ici 0) 0 := by
    refine hξ.derivative.congr_of_mem (fun s hs => ?_) self_mem_Ici
    rcases eq_or_lt_of_le hs with rfl | hs'
    · rw [h.heat.zero,ite_eq_left rfl,LinearIsometry.inner_map_map,inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]
    rw [ite_eq_right hs'.ne',heq hs',LinearIsometry.inner_map_map]
  exact neg_injective ((uniqueDiffWithinAt_Ici 0).eq_deriv _ hd₃ hd₄)

theorem physical (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    {A T P P' : ℝ} {f : ℝ → ℝ} (hA : 1 ≤ A)
    (hF : Upper (3-Δ) A (radial (3-Δ) T f))
    (hF' : Upper (3-Δ) A (radial (3-Δ) T (reverse f)))
    (hC : Corner.Circles G)
    (h₁ : Heat hν hS ha hl (vector (calibrate hν hS hp hQ hd).2.1 (radial (3-Δ) T f)) P)
    (h₂ : Heat hν hS ha hl (vector (calibrate hν hS hp hQ hd).2.1 (radial (3-Δ) T (reverse f))) P') :
    skew (calibrate hν hS hp hQ hd).2.1 G J T f = 2*π*(P-P') := by
  have hh := calibrate hν hS hp hQ hd
  let C := Rigid.Special.Axis.Dilation.Reality.plane hν V₀ τ
  let ξ := vector hh.2.1 (radial (3-Δ) T f)
  let η := vector hh.2.1 (radial (3-Δ) T (reverse f))
  let B := mirror (Disk.double_standard G two_pos)
  have hf := (Rigid.Special.Interior.system hν hS hp hQ hd hc).covariance
  obtain ⟨h₃,h₄⟩ := flip hd hf (common hν hS ha hl hn) hh.2.1
    (prepare_dimension hν hS hp hQ hd) hh.2.2 (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hA)
    hF hF'
  have hB : B.act (J ξ) = J η := by
    have hξ : C.act (J ξ) = J ξ := (Disk.Path.j_star r hν hS ha hl hn hu V₀
      ht he _).trans (congrArg J h₃)
    have hh' := Disk.physical_radius r hν hS ha hl hn hu hw ht he hp hd hf K hD hY two_pos ξ
    change B.act (C.act (J ξ)) =
      J (Disk.Path.atRadius hd hf (common hν hS ha hl hn) two_pos ξ) at hh'
    rw [hξ,Disk.Rotation.centred] at hh'
    exact hh'.trans (congrArg J h₄)
  have g := Trace.actual_grid hν hS ha hl hn hu hw ht he
  have hN : planeNet (G).net (Metric.ball 0 2) = disk G 2 :=
    (g.plane Metric.isOpen_ball).trans (disc_disk hν hS ha hl hn hu hw ht he 2)
  obtain ⟨V,hR⟩ := Rigid.Special.Axis.Dilation.physical_space hν hS ha hl hn hu hw ht he K
  obtain ⟨h,-⟩ := Rigid.Special.Axis.Dilation.physical_dilates hν hS ha hl hn hu hw ht he K hD hY
  have hp' : Priced hh.2.1 G J := priced hν hS r ha hl hn hu hw ht he hp hQ hd hc K hD hY hC
  obtain ⟨hx,hp₁⟩ := hp' hA hF
  have hp₂ := (hp' hA hF').2
  rw [hN] at hp₁ hp₂
  obtain ⟨hm,hP⟩ := heat r hν hS ha hl hn hu hw ht he hR h₁
  obtain ⟨hm',hP'⟩ := heat r hν hS ha hl hn hu hw ht he hR h₂
  have hB' : B.image (disk G 2) = (disk G 2).commutant := by
    rw [← Corner.double_disk]
    exact conjugation_image (Disk.double_standard G two_pos).1 (Disk.double_standard G two_pos).2
  have hb : B.act (J ξ) ∈ (along R unit).generatorDomain := by rw [hB]; exact hm'
  obtain ⟨D,h₅,h₆⟩ := disk_deriv hR h hm hb
  have h₇ : ⟪J ξ,D⟫_ℂ = Complex.I * ((P-P' : ℝ) : ℂ) := by
    change ⟪J ξ,D⟫_ℂ = Complex.I * ((Rigid.Special.Axis.Dilation.power R unit (J ξ) - Rigid.Special.Axis.Dilation.power R unit (B.act (J ξ)) : ℝ) : ℂ) at h₆
    rw [h₆,hB,hP,hP']
  rw [skew,cost,cost,hN]
  exact balance B hB (modularConjugation_vacuum _ _) hB' (disk_standard h two_pos)
    (origin_norm hν V₀ τ) hx hp₁ hp₂ h₅ h₇

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Generator
end
