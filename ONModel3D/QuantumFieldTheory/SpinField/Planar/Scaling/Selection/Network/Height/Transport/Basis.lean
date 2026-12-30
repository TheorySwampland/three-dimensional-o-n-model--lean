module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster

/-! Select an integer grid once to obtain the gap in the full
spectrum. The exclusion of nonmagnetic charges is applied separately
on each grid, including the one on which the wall is observed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical Filter MeasureTheory NonGaussian
open Equator.Rigid (Measured)
open Equator.Peak.Wall.Width.Intrinsic (physical_grid)
open Thermal.Dose.Transport.Physical.Mesh (surface)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {N : ℕ → ℕ}

theorem grids :
    ∃ (U : Ultrafilter ℕ) (W : Ultrafilter (ℕ × ℕ)),
      (U : Filter ℕ) ≤ atTop ∧ (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop := by
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
    refine ⟨fun h₀ => ?_⟩
    have hf : ∀ᶠ _ in (atTop : Filter ℕ).curry (atTop : Filter ℕ), False := by rw [h₀]; trivial
    exact (eventually_curry_iff.mp hf).exists.choose_spec.exists.choose_spec
  exact ⟨Ultrafilter.of (atTop : Filter ℕ),
    Ultrafilter.of ((atTop : Filter ℕ).curry (atTop : Filter ℕ)),
    Ultrafilter.of_le _,Ultrafilter.of_le _⟩

theorem log_top (hr : Uniqueness.Realizes ν S p N Q) :
    Tendsto (fun i => Real.log (N i)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hr.strict.tendsto_atTop)

theorem log_ratio (hr : Uniqueness.Realizes ν S p N Q) {U : Ultrafilter ℕ} :
    Tendsto (fun i => (N i : ℝ) / Real.exp (Real.log (N i))) U (𝓝 1) := by
  refine tendsto_const_nhds.congr fun i => ?_
  have hpos : 0 < (N i:ℝ) := Nat.cast_pos.mpr (hr.pos i)
  rw [Real.exp_log hpos,div_self hpos.ne']

theorem above (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ q > (3:ℝ), CommonGap Q q := by
  obtain ⟨N,hr⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  have ha := vanishing_reciprocal hr.strict hr.pos
  have hl := hr.limit.1
  have hn := (cluster_competes hν hS hp hQ).1
  obtain ⟨ρ,hρ,π,G,r⟩ := Recovery.Plane.exists_realization hS hl
  obtain ⟨U,W,hu,hW⟩ := grids
  have ht := log_top hr
  have he (i : ℕ) : (reciprocal (N i) (hr.pos i)).val = (Real.exp (Real.log (N i)))⁻¹ := by
    rw [Real.exp_log (Nat.cast_pos.mpr (hr.pos i))]
    rfl
  obtain ⟨d⟩ := surface r hν hS ha hl hn hu hW ht he hp hw
  exact common_gap (physical_grid r hν hS ha hl hn hu hW ht he) d.space d.speed
    d.heated.adjoint d.heated.compact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
