module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed

/-! The trace experiment at a fixed magnetic law. Sparse readings
suffice without a continuous heat observable on the cluster space or
a spectral input on the equality set. For an inversion patch a
single sequence of small readings suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Critical.Interaction Collision Filter NonGaussian Trace Orbit
open ConformalFieldTheory (HasPatch Patch)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {t : Trace.Trial} {H : ℝ → ℝ} {ℓ β : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : t.Tests ν S p mesh)

include hν hS hp hw

theorem patch (hh : ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, (t.band j).heat < ε) :
    HasPatch ν S := by
  have hu (i : ℕ) : ∃ j, i ≤ j ∧ (t.band j).heat < 1 / ((i:ℝ) + 1) := by
    obtain ⟨j,hj,he⟩ := ((hh (1 / ((i:ℝ)+1)) (by positivity)).and_eventually
      (eventually_ge_atTop i)).exists
    exact ⟨j,he,hj⟩
  choose u hle hu' using hu
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono hle tendsto_id
  have hh' : Tendsto (fun i => (t.band (u i)).heat) atTop (𝓝 0) :=
    squeeze_zero (fun i => (t.band (u i)).heat_nonneg) (fun i => (hu' i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Vanishing (mesh ∘ u) := vanishing.comp ht
  obtain ⟨k,P,hk,hl,_⟩ := probe_extract hν hS hp hv
  have hP : P ∈ clusterLaws ν S p := ⟨_,hv.subseq hk,hl.1⟩
  obtain ⟨_,hs,hc⟩ := primary_on_mesh hν hS hp (hv.subseq hk) hl.1
    (hw.vanishes hν hS hp vanishing (ht.comp hk.tendsto_atTop) (hh'.comp hk.tendsto_atTop))
  obtain ⟨_,_,hr,hm,_⟩ := Magnetic.reconstructs hν hS hp hP
  exact ⟨P,_,cluster_competes hν hS hp hP,hs,Patch.of_conformal hr.1 hm hc⟩

variable (hs : t.Sparse)
include hs

theorem conformal_of_fixed (hQ : Q ∈ clusterLaws ν S p) (hf : ∀ r, timeAct p r Q = Q) :
    Conformal (Magnetic.kernel Q) (Law.dimension p Q) := by
  refine (primary hν hS hp (Q := Q) hw ?_).2
  intro U hU ε hε
  obtain ⟨_,hh⟩ := shift hν hS hp hs hQ hε
  obtain ⟨r,_,hr⟩ := hh 0
  rw [hf r] at hr
  exact hr U hU

theorem measured_of_scales (hd : ∀ P ∈ clusterLaws ν S p, ∃ Δ, Scales P Δ) :
    Measured ν S p := by
  apply (measured_iff hν hS hp).mpr
  intro P hP
  obtain ⟨Δ,hΔ⟩ := hd P hP
  have hf := (fixed_iff_scales hν hS hp hP).mpr ⟨Δ,hΔ⟩
  have hc := conformal_of_fixed hν hS hp hw hs hP hf
  rw [Law.dimension_eq hν hS hp hP hΔ] at hc
  exact ⟨Δ,hΔ,hc⟩

theorem measured_of_speed (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Selection.Speed.Envelope H ℓ)
    (hv : ∀ i : Selection.Separate.Test, Selection.Speed.Bound H β
      (fun s => Selection.Separate.read i
        (law ν S (probeUnit ν S p) (Selection.Speed.spacing s)))) :
    Measured ν S p :=
  measured_of_scales hν hS hp hw hs fun _ hP =>
    ⟨_,Selection.Observation.scales_of_speed hν hS hp hℓ hβ hH hv _ hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
