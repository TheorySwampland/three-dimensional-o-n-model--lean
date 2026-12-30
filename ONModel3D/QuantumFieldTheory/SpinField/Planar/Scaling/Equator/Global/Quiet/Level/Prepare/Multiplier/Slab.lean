module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Trim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Bounded Lipschitz functions of a plane trace are physical multipliers.
Every finite approximation uses lattice sites of the original rectangle,
and the bound on the function is preserved. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open Equator.Loop.Time
open Recovery.Plane (Realization project space)
open Recovery.Plane.Embedding (j)
open Light.Plane (samplePoint rectangle localNet)
open Rigid.Special.Axis
open Rigid.Special.Axis.Probe (fitted_digit box_continuous box_bound)
open Rigid.Special.Axis.Margin (fieldLeg slabTest slab_sample_cost)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open NonGaussian.Charge.Truncation (clip_eq)
open scoped Topology ContDiff

/-- A plane trace represented by a real reading in the plane record. -/
structure SlabReading {Q : FieldLaw 2} {M : MomentFamily 2} (hm : RepresentsMoments Q M)
    (ψ : Plane → ℝ) (X : Field 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  measurable : Measurable[zeroRecord] X
  limit : ∃ Y : space Q, Tendsto (fun k => fieldLeg hm (slabTest k smooth compact)) atTop (𝓝 Y.val) ∧
    ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ)

section Bound

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {X Y : Ξ → ℝ} {f : ℝ → ℝ} {k D : ℝ}

private theorem lip_square (hf : Continuous f)
    (hlip : ∀ y x, |f y - f x| ≤ k * |y - x|) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun ξ => (Y ξ - X ξ)^2) ρ)
    (he : (∫ ξ, (Y ξ - X ξ)^2 ∂ρ) ≤ D/k^2) (hk : 0 < k) :
    Integrable (fun ξ => (f (Y ξ) - f (X ξ))^2) ρ ∧
      (∫ ξ, (f (Y ξ) - f (X ξ))^2 ∂ρ) ≤ D := by
  have hb (ξ : Ξ) : (f (Y ξ) - f (X ξ))^2 ≤ k^2 * (Y ξ - X ξ)^2 := by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hlip (Y ξ) (X ξ)) 2
  have hm := ((hf.measurable.comp hY).sub (hf.measurable.comp hX)).pow_const 2
  have hu := hi.const_mul (k^2)
  have hv : Integrable (fun ξ => (f (Y ξ) - f (X ξ))^2) ρ :=
    hu.mono' hm.aestronglyMeasurable (.of_forall fun ξ => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hb ξ))
  refine ⟨hv,(integral_mono hv hu hb).trans ?_⟩
  rw [integral_const_mul,mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos hk)).mp he

end Bound

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu hv ht he
local notation "htU" => ht.mono_left hu

theorem slab_multiplier (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M} {ψ : Plane → ℝ} {X : Field 2 → ℝ}
    (b : SlabReading hm ψ X) {d e : ℂ} (hs : Transfer.planeComplex '' tsupport ψ ⊆ rectangle d e)
    {f : ℝ → ℝ} {k c : ℝ} (hf : Continuous f) (hk : 0 < k) (hc : 0 < c)
    (hlip : ∀ y x, |f y - f x| ≤ k * |y - x|) (hb : ∀ x, |f x| ≤ c) :
    Multiplier (localNet hν hv htU (rectangle d e)) j₀ c (f ∘ X) := by
  obtain ⟨Y,hY,hx⟩ := b.limit
  have hX := hf.measurable.comp b.measurable
  have hm' := (hX.mono zeroRecord_le le_rfl).comp r.field.measurable
  have h : Multiplier (localNet hν hv htU (rectangle d e)) j₀ 1 (Probe.box c ∘ f ∘ X) := by
    refine multiplier_of_fits r hν hS ha hl hn hu hv ht he
      ((box_continuous c).measurable.comp hX) (fun _ => box_bound hc _) fun ε hε => ?_
    obtain ⟨m,hcost⟩ := (slab_sample_cost r hν hS hp ha hl hQ hm b.smooth b.compact hY hx
      (show 0 < ε/9*c^2/k^2 by positivity)).exists
    filter_upwards [hcost] with n hn'
    obtain ⟨A,⟨u,v,hsub,hA⟩,hdep⟩ :=
      Transfer.slab_sample_inRect (V := pure (n,0,0)) hS (probeUnit ν S p) he
        (Set.Subset.refl _) b.smooth b.compact (Set.Subset.refl _) hs m
    rw [Ultrafilter.coe_pure,eventually_pure] at hA
    have hi : ∀ x ∈ A n, samplePoint t n x ∈ rectangle d e :=
      fun x hy => hsub (hA x hy)
    let D := Trace.sample S (probeUnit ν S p) (a n) (slabTest m b.smooth b.compact) true
    have hD : Measurable D := Trace.measurable_sample hS _ _ _ _
    have hu := lip_square hf hlip ((b.measurable.mono zeroRecord_le le_rfl).comp r.field.measurable)
      (hD.comp (r.mesh n).measurable) hn'.1 hn'.2 hk
    exact fitted_digit (r.mesh n) hm' (hf.measurable.comp hD) hi
      (fun _ _ heq => congrArg f (hdep n heq)) hc hε hu.1 hu.2
  have h' := h.smul c
  rw [abs_of_pos hc,mul_one] at h'
  refine h'.congr (.of_forall fun w => ?_)
  change c * (NonGaussian.Charge.Truncation.clip c (f (X w)) / c) = f (X w)
  rw [clip_eq (hb _),mul_div_cancel₀ _ hc.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
