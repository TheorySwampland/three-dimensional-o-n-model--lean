module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Geometric.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Geometric.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Span
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiply.Strong

/-! Multipliers act on the plane vectors through operators that commute with all bounded
functions of the plane record. A motion that acts on the plane vectors by a change of the
record therefore moves multipliers to operators that commute with multipliers there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Rigid.Special
open Equator.Rigid.Special.Axis.Dilation (Space Speed core unit Reality.plane)
open Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.Pressure (heat)
open scoped Topology

open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Sheet (multiplier multiplier_apply mul_strong)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)

/-- A motion acts on the embedded plane vectors by a change of the plane record. -/
@[expose] def Composes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μ : FieldLaw 2} (j : space μ →ₗᵢ[ℂ] H)
    (w : Motion H) : Prop :=
  ∃ u : space μ ≃ₗᵢ[ℂ] space μ, (∀ x, w (j x) = j (u x)) ∧
    ∀ F hF hb, ∃ F' hF' hb', ∀ x, multiplier μ F hF hb (u x) = u (multiplier μ F' hF' hb' x)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net (Light.Plane.realize hν v₀ τ) N J
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ
local notation "Θ" => Reality.plane hν v₀ τ


include r in
/-- A multiplier acts on the plane vectors by an operator that commutes with all bounded
functions of the plane record. -/
theorem plane_action {A : Hilbert hν v₀ τ →L[ℂ] Hilbert hν v₀ τ} (hA : A ∈ D₀) :
    ∃ α : space μ →L[ℂ] space μ, (∀ x, A (J x) = J (α x)) ∧ ∀ F hF hb, Commute α (multiplier μ F hF hb) := by
  have hm := Planar.Recovery.Plane.Arm.Magnetic.magnetic r hν hS ha hl hn hu hW ht he
  have hcom {B : Hilbert hν v₀ τ →L[ℂ] Hilbert hν v₀ τ} (hB : B ∈ D₀) : A * B = B * A :=
    (VonNeumannAlgebra.mem_commutant_iff.mp (hm.masa.ge hB) A hA)
  have hr (x : space μ) : A (J x) ∈ Set.range J := by
    rw [← hm.span]
    have h₁ : J x ∈ closure (Set.range fun B : D₀ => B.val Ω) := by rw [hm.span]; exact ⟨x, rfl⟩
    refine closure_mono ?_ (image_closure_subset_closure_image A.continuous ⟨_, h₁, rfl⟩)
    rintro _ ⟨_, ⟨B, rfl⟩, rfl⟩
    exact ⟨⟨A * B.val, mul_mem hA B.property⟩, rfl⟩
  let α : space μ →L[ℂ] space μ := (J).toContinuousLinearMap.adjoint.comp (A.comp (J).toContinuousLinearMap)
  have hα (x : space μ) : A (J x) = J (α x) := by
    obtain ⟨y, hy⟩ := hr x
    have h₁ : α x = y := by
      change (J).toContinuousLinearMap.adjoint (A (J x)) = y
      rw [← hy]
      exact DFunLike.congr_fun (J).adjoint_comp_self y
    rw [h₁, hy]
  refine ⟨α, hα, fun F hF hb => ContinuousLinearMap.ext fun x => ?_⟩
  have hi := Planar.Recovery.Plane.Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  have happ (n : ℕ) := Recovery.Plane.Arm.Exhaust.approximate r hν hS ha hl hn hu hi he hF hb
    (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
  choose C g b hC _ hg bg hd hfit hs using happ
  have hc (n : ℕ) (y : space μ) : α (multiplier μ (g n) (hg n) (bg n) y) = multiplier μ (g n) (hg n) (bg n) (α y) := by
    obtain ⟨h₁, h₂⟩ := Planar.Recovery.Plane.Arm.Diagonal.lift r hν hS ha hl hn hu hW ht he (hC n) (hfit n) (hg n) (bg n) (hs n)
    refine (J).injective ?_
    rw [← hα, ← h₂, ← h₂, ← hα]
    exact DFunLike.congr_fun (hcom h₁) (J y)
  have hlim : Tendsto (fun n => ∫ φ, (g n φ - F φ) ^ 2 ∂μ.toMeasure) atTop (𝓝 0) := by
    have h₁ (n : ℕ) : ∫ φ, (g n φ - F φ) ^ 2 ∂μ.toMeasure = lpNorm (F - g n) 2 μ.toMeasure ^ 2 := by
      have hf : AEStronglyMeasurable (F - g n) μ.toMeasure :=
        ((hF.mono zeroRecord_le le_rfl).sub ((hg n).mono zeroRecord_le le_rfl)).aestronglyMeasurable
      have h₂ : 0 ≤ ∫ φ, ‖(F - g n) φ‖ ^ (2:ℝ) ∂μ.toMeasure := integral_nonneg fun _ => by positivity
      rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat,
        ← Real.rpow_natCast, ← Real.rpow_mul h₂]
      norm_num
      refine integral_congr_ae (.of_forall fun φ => ?_)
      change (g n φ - F φ) ^ 2 = (F φ - g n φ) ^ 2
      ring
    simp only [h₁]
    have h₃ : Tendsto (fun n => lpNorm (F - g n) 2 μ.toMeasure) atTop (𝓝 0) :=
      squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h₃.pow 2
  have hstrong (y : space μ) : Tendsto (fun n => multiplier μ (g n) (hg n) (bg n) y) atTop (𝓝 (multiplier μ F hF hb y)) := by
    refine tendsto_subtype_rng.mpr ?_
    simp only [multiplier_apply]
    exact mul_strong μ.toMeasure g F (fun n => (hg n).mono zeroRecord_le le_rfl) (hF.mono zeroRecord_le le_rfl) bg hb hlim y.val
  have h₁ := (α.continuous.tendsto _).comp (hstrong x)
  exact tendsto_nhds_unique h₁ ((hstrong (α x)).congr fun n => (hc n x).symm)

include r in
/-- A motion that composes with a change of the plane record keeps the commutation of
multipliers on the vacuum. -/
theorem plane_commute {w : Motion (Hilbert hν v₀ τ)} (hw : Composes J w) :
    ∀ A ∈ D₀, ∀ B ∈ D₀, w.conjStarAlgEquiv A (B Ω) = B (w.conjStarAlgEquiv A Ω) := by
  intro A hA B hB
  obtain ⟨u, hu', hm⟩ := hw
  obtain ⟨α, hα, cα⟩ := plane_action r hν hS ha hl hn hu hW ht he hA
  obtain ⟨β, hβ, cβ⟩ := plane_action r hν hS ha hl hn hu hW ht he hB
  let q := u.conjStarAlgEquiv α
  have hq (x : space μ) : w.conjStarAlgEquiv A (J x) = J (q x) := by
    have h₁ : w.symm (J x) = J (u.symm x) := by
      rw [LinearIsometryEquiv.symm_apply_eq, hu', LinearIsometryEquiv.apply_symm_apply]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h₁, hα, hu']
    exact congrArg J (LinearIsometryEquiv.conjStarAlgEquiv_apply_apply u α x).symm
  have cq (F hF hb) : Commute q (multiplier μ F hF hb) := by
    obtain ⟨F', hF', hb', h₁⟩ := hm F hF hb
    refine ContinuousLinearMap.ext fun x => ?_
    change q (multiplier μ F hF hb x) = multiplier μ F hF hb (q x)
    have h₂ : u.symm (multiplier μ F hF hb x) = multiplier μ F' hF' hb' (u.symm x) := by
      rw [LinearIsometryEquiv.symm_apply_eq, ← h₁, LinearIsometryEquiv.apply_symm_apply]
    have h₃ : α (multiplier μ F' hF' hb' (u.symm x)) = multiplier μ F' hF' hb' (α (u.symm x)) :=
      DFunLike.congr_fun (cα F' hF' hb').eq _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h₂, h₃, h₁]
  have hΩ := Planar.Recovery.Plane.Embedding.j_vacuum r hν hS ha hl hn hu v₀ ht he
  rw [← hΩ, hβ, hq, hq, hβ]
  exact congrArg J (DFunLike.congr_fun (record_commute cq cβ).eq _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
