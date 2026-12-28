module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Multiplier
import Mathlib.Tactic.FieldSimp

/-! A fixed odd block map is exactly a dilation of the reciprocal
mesh. The ratio of probe units therefore has the same limit along
any filter realizing the given scale-invariant cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit

open MeasureTheory Filter Critical Critical.Interaction NonGaussian Scaling
open Equator.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Layer.Band.Tree (combine width_combine)
open Bump (mesh)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {Δ : ℝ} {l : Filter ℕ}

theorem scale (hν : IsFreeBoundaryState betaChi ν) (L : ℕ) :
    (normalization hν (mesh L)).val = Bump.scale ν L := by
  have hw : 0 < (width L:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have hb := Threshold.boxSum_pos hν (width L)
  rw [← Real.sqrt_sq (normalization hν (mesh L)).property.le]
  apply congrArg Real.sqrt
  change (amplitude ν (meshRadius (mesh L)) / ((width L : ℝ)⁻¹)^3)^2 = _
  rw [show meshRadius (mesh L) = width L from meshRadius_reciprocal _ (width_pos _)]
  change ((Real.sqrt ((width L:ℝ)^3 * boxSum ν (width L)))⁻¹ / ((width L:ℝ)⁻¹)^3)^2 = _
  rw [div_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem vanishing : Tendsto mesh atTop atBot :=
  Ratio.tendsto_atBot_of_vanishing (vanishing_reciprocal (r := width)
    (fun _ _ h => by unfold width; omega) width_pos)

theorem mesh_combine (m L : ℕ) : mesh (combine m L) = Dilation.mesh (mesh m) (mesh L) := by
  apply Subtype.ext
  change (width (combine m L):ℝ)⁻¹ = (width m:ℝ)⁻¹ * (width L:ℝ)⁻¹
  rw [width_combine,Nat.cast_mul,mul_inv_rev]

theorem scale_visit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hd : Scales μ Δ) (r : Spacing) :
    let F := focus ν S p μ
    Tendsto (Dilation.mesh r) F F ∧
      Tendsto (fun a => probeNorm ν S p (Dilation.mesh r a) / probeNorm ν S p a)
        F (𝓝 (r.val^Δ)) := by
  let F := focus ν S p μ
  have : F.IsCountablyGenerated := visit_countablyGenerated hν hS hp μ
  have he (a : ℕ → Spacing) (ha : Tendsto a atTop F) :
      Tendsto (Dilation.mesh r ∘ a) atTop F ∧
      Tendsto (fun j => probeNorm ν S p (Dilation.mesh r (a j)) / probeNorm ν S p (a j))
        atTop (𝓝 (r.val^Δ)) := by
    obtain ⟨ht,h⟩ := tendsto_inf.mp ha
    have hc := tendsto_comap_iff.mp h
    have hb := fixed_mesh hν hS hp (a := a) (tendsto_spacing_zero.comp ht)
      hc r
    rw [act_eq_of_scales hν hS hp hμ hd,gain_eq_rpow hν hS hp hμ hd] at hb
    exact ⟨focus_tendsto ((Dilation.tendsto_mesh r).comp ht) hb.1,hb.2⟩
  exact ⟨tendsto_of_seq_tendsto fun a ha => (he a ha).1,
    tendsto_of_seq_tendsto fun a ha => (he a ha).2⟩

theorem continued (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hd : Scales μ Δ)
    (ht : Tendsto id l atTop)
    (hl : Tendsto (fun L => law ν S (probeUnit ν S p) (mesh L)) l (𝓝 μ)) (m k : ℕ) :
    Tendsto ((combine m)^[k]) l atTop ∧
      Tendsto (fun L => mesh ((combine m)^[k] L)) l (focus ν S p μ) := by
  induction k with
  | zero => exact ⟨ht,focus_tendsto (vanishing.comp ht) hl⟩
  | succ k ih =>
    constructor
    · refine tendsto_atTop_mono ?_ ih.1
      intro L
      rw [Function.iterate_succ_apply']
      exact Nat.le_add_left _ _
    simp only [Function.iterate_succ_apply',mesh_combine]
    exact (scale_visit hν hS hp hμ hd (mesh m)).1.comp ih.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit
