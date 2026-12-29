module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Heat.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Heat
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull

/-! Bounded plane predictions associated with strongly convergent bulk
observations represent vectors of the original magnetic plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Heat

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Ultra (sections vector norm_vector)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
  (Realization face face_le project)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Pull (distance_sq measurable_value)
open Recovery.Plane.Embedding (subspace sample insert)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Scaling.Selection.Letter.Packet.Field.Plane.Projection (represents)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_inner)
open scoped Topology ComplexInnerProductSpace

local notation "Ω" => SpinConfiguration 2

theorem moved_measurable (b : Reading) (m : ℕ) : Measurable (movedValue b m) :=
  (measurable_value b).comp (continuous_shift _).measurable

def predict (ν : ProbabilityMeasure Ω) (x : Lp ℂ 2 ν.toMeasure) : Plane.Whole ν :=
  (subspace ν.toMeasure face_le).orthogonalProjectionOnto x

def predicted (ν : ProbabilityMeasure Ω) (x : ℕ → Lp ℂ 2 ν.toMeasure)
    (C : ℝ) (hx : ∀ i, ‖x i‖ ≤ C) : sections (Plane.family ν) :=
  ⟨fun i => predict ν (x i),C,fun i =>
    ((subspace ν.toMeasure face_le).norm_starProjection_apply_le _).trans (hx i)⟩

theorem complexVector_norm {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    (x : Lp ℝ 2 μ) : ‖complexVector x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),complexVector_inner]
  change Real.sqrt (inner ℝ x x) = ‖x‖
  rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem predict_dist_sq (ν : ProbabilityMeasure Ω) {X Z : Ω → ℝ}
    (hX : MemLp X 2 ν.toMeasure) (hZ : MemLp Z 2 ν.toMeasure) :
    ‖predict ν (complexVector (hX.toLp X)) - predict ν (complexVector (hZ.toLp Z))‖^2 =
      ∫ σ, ((ν.toMeasure[X | face]) σ - (ν.toMeasure[Z | face]) σ)^2 ∂ν.toMeasure := by
  let P := Recovery.Plane.Transport.record ν.toMeasure face_le
  have he {Y : Ω → ℝ} (hY : MemLp Y 2 ν.toMeasure) :
      ⇑(P.starProjection (hY.toLp Y)) =ᵐ[ν.toMeasure] ν.toMeasure[Y | face] :=
    (represents face_le _).trans (condExp_congr_ae hY.coeFn_toLp)
  change ‖(subspace ν.toMeasure face_le).starProjection (complexVector (hX.toLp X)) -
      (subspace ν.toMeasure face_le).starProjection (complexVector (hZ.toLp Z))‖^2 = _
  rw [Embedding.projection_real,Embedding.projection_real]
  let J := Complex.ofRealCLM.compLpL 2 ν.toMeasure
  change ‖J (P.starProjection (hX.toLp X)) - J (P.starProjection (hZ.toLp Z))‖^2 = _
  rw [← map_sub J]
  change ‖complexVector (P.starProjection (hX.toLp X) - P.starProjection (hZ.toLp Z))‖^2 = _
  rw [complexVector_norm,← dist_eq_norm]
  exact distance_sq (he hX) (he hZ)

theorem predict_moved {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) (b : Reading) (m : ℕ)
    (hX : MemLp (movedValue b (2*m)) 2 ν.toMeasure) :
    predict ν (complexVector (hX.toLp _)) = (Plane.step hν ^ m) (b.lattice ν) := by
  rw [Plane.level]
  apply congrArg (subspace ν.toMeasure face_le).orthogonalProjectionOnto
  apply Lp.ext
  have hb := (b.lattice_ae ν)
  have hshift := Thermal.Bond.shift_preserves hν (Pi.single 0 ((2*m : ℕ) : ℤ))
  refine ((Complex.ofRealCLM.coeFn_compLp' (hX.toLp _)).trans
    (hX.coeFn_toLp.fun_comp Complex.ofRealCLM)).trans ?_
  exact ((Plane.timeTranslate_ae hν ((2*m : ℕ) : ℤ) (b.lattice ν).val).trans
    (hshift.quasiMeasurePreserving.ae_eq_comp hb)).symm

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

/-- Pullback and conditioning send a bounded bulk sequence with a
strong magnetic limit to its exact projected magnetic vector. -/
theorem prediction_vector (u : ℕ → Lp ℂ 2 ν.toMeasure) (C : ℝ) (hb : ∀ i, ‖u i‖ ≤ C)
    {x : Lp ℂ 2 μ.toMeasure}
    (hx : Tendsto (fun i => Embedding.pull (r.mesh i) (u i)) U (𝓝 (Embedding.pull r.field x))) :
    vector U (predicted ν u C hb) =
      Embedding.whole r hν hS ha hl hn hu (project μ x) := by
  let f := predicted ν u C hb
  let y := project μ x
  let P (i : ℕ) := subspace ρ (Recovery.Plane.Transport.pulled_le (r.mesh i) face_le)
  have h₀ : Tendsto (fun i => (P i).starProjection (Embedding.pull r.field x)) U (𝓝 (Embedding.pull r.field y.val)) :=
    (Embedding.limit_complex (J := ⟨zeroRecord,zeroRecord_le⟩) r
      (r.plane hν hS ha hl hn) x).mono_left hu
  have hf : Tendsto (fun i => insert (r.mesh i) face_le (f.val i)) U (𝓝 (Embedding.pull r.field y.val)) := by
    have he (i : ℕ) : insert (r.mesh i) face_le (f.val i) =
        (P i).starProjection (Embedding.pull (r.mesh i) (u i)) := by
      change insert (r.mesh i) face_le (predict ν (u i)) = _
      rw [predict,← Embedding.sample_own (r.mesh i) face_le,Embedding.sampled]
    simp only [he]
    apply tendsto_of_tendsto_of_dist h₀
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (tendsto_iff_dist_tendsto_zero.mp hx)
    simp only [dist_eq_norm,← map_sub]
    exact ((P i).norm_starProjection_apply_le _).trans_eq (norm_sub_rev _ _)
  have hlat := (Embedding.lattice_limit r hν hS ha hl hn y).mono_left hu
  rw [Embedding.whole_apply,← sub_eq_zero,← map_sub,← norm_eq_zero]
  have hd := hf.dist hlat
  rw [dist_self] at hd
  refine tendsto_nhds_unique (norm_vector U (f - Embedding.lattice r y)) (hd.congr fun i => ?_)
  rw [(insert (r.mesh i) face_le).dist_map,dist_eq_norm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Heat
end
