module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit.Scale
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.Tactic.FieldSimp

/-! Every fixed sequence of odd coarsenings of a visit has
the original limiting law in the measured box normalization.
The power prescribed by the scaling dimension cancels the
magnetic change of unit with limiting multiplier exactly one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit

open MeasureTheory Filter Critical Critical.Interaction NonGaussian Scaling
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Layer.Band.Tree (combine)
open Layer.Match.Stair (multiplier)
open Bump (mesh)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {Δ : ℝ} {c : Spacing}

private theorem cancel {α β x y z : ℝ} (hb : 0 < β) (hx : 0 < x) (hy : 0 < y) :
    z * ((α*x)/(β*y)) * (y/x) = z*α/β := by field_simp

theorem visits (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hd : Scales μ Δ) :
    ∃ c : Spacing, ∀ {l : Filter ℕ}, Tendsto id l atTop →
    Tendsto (fun L => law ν S (probeUnit ν S p) (mesh L)) l (𝓝 μ) →
    ∀ m k : ℕ, let r := (combine m)^[k]
    HasFieldLimit l (fun L => law ν S (normalization hν) (mesh (r L)))
      (μ.map (fun ω => c.val • ω)) ∧
    Tendsto (fun L => multiplier ν m (r L) ((width m:ℝ)^Δ)) l (𝓝 1) := by
  obtain ⟨c,hc⟩ := reference hν hS hp hμ
  refine ⟨c,?_⟩
  intro l ht hl m k
  let r (j : ℕ) := (combine m)^[j]
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ width i by unfold width; omega) tendsto_id
  have ha (j : ℕ) := continued hν hS hp hμ hd ht hl m j
  have hv (j : ℕ) :
      HasFieldLimit l (fun L => law ν S (normalization hν) (mesh (r j L)))
        (μ.map (fun ω => c.val • ω)) ∧
      Tendsto (fun L => factor hν S p (mesh (r j L))) l (𝓝 c.val) := by
    have hh := tendsto_comap_iff.mp (tendsto_inf.mp (ha j).2).2
    exact hc.on_mesh hν hS hp (N := width ∘ r j) (fun _ => width_pos _) (hw.comp (ha j).1) hh
  refine ⟨(hv k).1,?_⟩
  have hm := (scale_visit hν hS hp hμ hd (mesh m)).2.comp (ha k).2
  have hp' : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have he : (mesh m).val ^ Δ = ((width m:ℝ)^Δ)⁻¹ := Real.inv_rpow hp'.le _
  rw [he] at hm
  have hu := (((hv k).2.div (hv (k+1)).2 c.property.ne').const_mul ((width m:ℝ)^Δ)).mul hm
  rw [div_self c.property.ne',mul_one,mul_inv_cancel₀ (Real.rpow_pos_of_pos hp' Δ).ne'] at hu
  have hs (j : ℕ) := ((tendsto_inf.mp (ha j).2).1).eventually (probe_pos hν hS hp)
  refine hu.congr' ?_
  filter_upwards [hs k,hs (k+1)] with L hx hy
  have hstep : r (k+1) L = combine m (r k L) := Function.iterate_succ_apply' _ _ _
  change 0 < probeNorm ν S p (mesh (r (k+1) L)) at hy
  rw [hstep] at hy
  simp only [Function.comp_apply,Pi.div_apply,factor,scale,hstep,← mesh_combine,multiplier]
  exact cancel (Bump.scale_pos hν _) hx hy

theorem joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hd : Scales μ Δ)
    {l : Filter ℕ} [l.NeBot] (ht : Tendsto id l atTop)
    (hl : Tendsto (fun L => law ν S (probeUnit ν S p) (mesh L)) l (𝓝 μ))
    (hb : Tendsto (fun L => law ν S (normalization hν) (mesh L)) l
      (𝓝 (μ.map (fun ω => c.val • ω)))) (m k : ℕ) :
    let r := (combine m)^[k]
    HasFieldLimit l (fun L => law ν S (normalization hν) (mesh (r L)))
      (μ.map (fun ω => c.val • ω)) ∧
    Tendsto (fun L => multiplier ν m (r L) ((width m:ℝ)^Δ)) l (𝓝 1) := by
  obtain ⟨d,h⟩ := visits hν hS hp hμ hd
  have := OrderedPhase.fieldLaw_t2Space 2
  have he : μ.map (fun ω => d.val • ω) = μ.map (fun ω => c.val • ω) :=
    tendsto_nhds_unique (h ht hl m 0).1.1 hb
  rw [← he]
  exact h ht hl m k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit
