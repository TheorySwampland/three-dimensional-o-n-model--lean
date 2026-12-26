module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CommonReflection
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! One positive-time spin polynomial represents the whole linear
combination. Its reflected square is nonnegative on each mesh, and
convergence of all magnetic words passes the inequality to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror

open Critical Filter MeasureTheory NonGaussian
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeTimeReflection)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

namespace Lattice

variable {P Q R : SpinConfiguration 2 → ℂ}

private theorem kernel_symm (hc : HasCubicSymmetry ν) (hp : Continuous P) (hq : Continuous Q) :
    kernel ν P Q = kernel ν Q P := by
  let T := fun σ : SpinConfiguration 2 => σ ∘ latticeTimeReflection
  have hT : Continuous T := continuous_reflectConfig _
  have ht (σ) : T (T σ) = σ := funext fun x => congrArg σ (reflect_site_twice x)
  have h := integral_map hc.reflect.aemeasurable
    ((Complex.continuous_conj.comp (hp.comp hT)).mul hq).aestronglyMeasurable
  rw [hc.reflect.map_eq] at h
  change (∫ σ, starRingEnd ℂ (P (T σ)) * Q σ ∂ν.toMeasure) =
    ∫ σ, starRingEnd ℂ (P (T (T σ))) * Q (T σ) ∂ν.toMeasure at h
  unfold kernel
  rw [h, ← Complex.conj_re (∫ σ, starRingEnd ℂ (Q (T σ)) * P σ ∂ν.toMeasure),
    ← integral_conj]
  apply congrArg Complex.re
  exact integral_congr_ae (Eventually.of_forall fun σ => by
    dsimp only
    rw [ht, map_mul, starRingEnd_self_apply, mul_comm])

private theorem kernel_add (ν : State) (c : ℝ)
    (hp : Continuous P) (hq : Continuous Q) (hr : Continuous R) :
    kernel ν (fun σ => (c : ℂ) * P σ + Q σ) R = c * kernel ν P R + kernel ν Q R := by
  have hi (f : SpinConfiguration 2 → ℂ) (hf : Continuous f) :
      Integrable (fun σ => starRingEnd ℂ (f (σ ∘ latticeTimeReflection)) * R σ) ν.toMeasure :=
    Continuous.integrable_of_hasCompactSupport
      ((Complex.continuous_conj.comp (hf.comp (continuous_reflectConfig _))).mul hr)
      (.of_compactSpace _)
  simp only [kernel, map_add, map_mul, Complex.conj_ofReal, add_mul, mul_assoc]
  rw [integral_add ((hi _ hp).const_mul _) (hi _ hq), integral_const_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

variable (S z) (a : Spacing)

def linear : Packet → SpinConfiguration 2 → ℂ
  | [] => fun _ => 0
  | (c,W)::L => fun σ => (c : ℂ) * read S z a W σ + linear L σ

variable {S z} (hS : IsRawField S) (z : UnitFn)

include hS in
theorem continuous_linear (L : Packet) : Continuous (linear S z a L) := by
  induction L with
  | nil => exact continuous_const
  | cons p L ih => exact (continuous_const.mul (continuous_read hS z a p.2)).add ih

include hS in
theorem reads_linear {L : Packet} (hL : Valid 0 L) :
    ∀ᶠ r in atTop, ReadsPositiveTime r (linear S z a L) := by
  induction L with
  | nil => exact Eventually.of_forall fun _ _ _ _ => rfl
  | cons p L ih =>
    obtain ⟨hp,hl⟩ := List.forall_mem_cons.mp hL
    filter_upwards [reads_word hS z a hp, ih hl] with r hr hs σ τ he
    simp only [linear, hr σ τ he, hs σ τ he]

include hS in
private theorem row (hc : HasCubicSymmetry ν) (c : ℝ) (W : Word) (L : Packet) :
    (L.map fun q => c * q.1 * form (law ν S z a) 0 W q.2).sum =
      c * kernel ν (read S z a W) (linear S z a L) := by
  induction L with
  | nil => simp [linear, kernel]
  | cons q L ih =>
    have hw := continuous_read hS z a W
    have hq := continuous_read hS z a q.2
    have hl := continuous_linear a hS z L
    rw [List.map_cons, List.sum_cons, ih, form_eq hS z a,
      kernel_symm hc hw (continuous_linear a hS z (q::L)), linear,
      kernel_add ν q.1 hq hl hw, kernel_symm hc hq hw, kernel_symm hc hl hw]
    ring

include hS in
theorem pairing_eq (hc : HasCubicSymmetry ν) (L R : Packet) :
    pairing (law ν S z a) 0 L R = kernel ν (linear S z a L) (linear S z a R) := by
  induction L with
  | nil => simp [linear, kernel, pairing]
  | cons p L ih =>
    rw [pairing, List.map_cons, List.sum_cons, row a hS z hc, ← pairing, ih, linear]
    exact (kernel_add ν p.1 (continuous_read hS z a p.2)
      (continuous_linear a hS z L) (continuous_linear a hS z R)).symm

theorem positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) {L : Packet} (hL : Valid 0 L) :
    0 ≤ pairing (law ν S z a) 0 L L := by
  have hr := (Threshold.reflected hν).1
  obtain ⟨r,hl⟩ := (reads_linear a hS z hL).exists
  rw [pairing_eq a hS z hr.cubic]
  exact ((timeReflection_of_axis (hr.axis 0 0)).complex hr.cubic r _
    (continuous_linear a hS z L) hl).2

theorem symmetric (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (L R : Packet) :
    pairing (law ν S z a) 0 L R = pairing (law ν S z a) 0 R L := by
  have hc := (Threshold.reflected hν).1.cubic
  rw [pairing_eq a hS z hc, pairing_eq a hS z hc]
  exact kernel_symm hc (continuous_linear a hS z L) (continuous_linear a hS z R)

end Lattice

private theorem sum_limit {α : Type} {f : Spacing → α → ℝ} {g : α → ℝ}
    (L : List α) (h : ∀ p, Tendsto (fun a => f a p) atBot (𝓝 (g p))) :
    Tendsto (fun a => (L.map (f a)).sum) atBot (𝓝 (L.map g).sum) := by
  induction L with
  | nil => exact tendsto_const_nhds
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h p).add ih

theorem pairing_limit (h : Input ν S z μ Δ) (t : ℝ) (L R : Packet) :
    Tendsto (fun a => pairing (law ν S z a) t L R) atBot (𝓝 (pairing μ t L R)) := by
  refine sum_limit L fun p => sum_limit R fun q => ?_
  exact ((Complex.continuous_re.tendsto _).comp (tendsto_moment h.limit _ _)).const_mul _

theorem zero_nonneg (h : Input ν S z μ Δ) {L : Packet} (hL : Valid 0 L) :
    0 ≤ pairing μ 0 L L :=
  ge_of_tendsto' (pairing_limit h 0 L L) fun a => Lattice.positive a h.free h.raw z hL

theorem zero_symm (h : Input ν S z μ Δ) (L R : Packet) :
    pairing μ 0 L R = pairing μ 0 R L :=
  tendsto_nhds_unique_of_eventuallyEq (pairing_limit h 0 L R) (pairing_limit h 0 R L)
    (Eventually.of_forall fun a => Lattice.symmetric a h.free h.raw z L R)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror
end
