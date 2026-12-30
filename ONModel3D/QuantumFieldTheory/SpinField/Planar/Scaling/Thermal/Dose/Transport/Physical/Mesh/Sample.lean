module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Contour
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System

/-! Select the tensor and its templates before choosing the
integer mesh. The contour price and the starting depth therefore
work on every realization of the fixed law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical NonGaussian MeasureTheory Filter
open Equator.Rigid (Measured)
open Equator.Rigid.Special.Axis.Purity.Insert (Grid Column)
open Equator.Rigid.Special.Axis.Purity (frame)
open Equator.Rigid.Special.Radial
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Planar.Recovery.Plane (Realization exists_realization)
open Planar.Recovery.Strong.Mesh (field)
open Thermal.Dose.Transport.Physical (fiber motion realizes)
open Thermal.Dose.Transport.Physical.Mesh (Surface surface at_log)
open Thermal.Exclusion.Delete.Exterior (System)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction.Window (budget budget_pos)
open scoped Topology

local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

set_option maxHeartbeats 1100000 in
theorem samples_of_charged (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hf : ∃ n C, 0 < C ∧ Thermal.Dose.Transport.Flow ν n C)
    (h : ∀ {N : ℕ → ℕ} (hr : Uniqueness.Realizes ν S p N Q) {a : ℕ → Spacing}
        (ha : Vanishing a) (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
        (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
        (he : ∀ i, (a i).val = (Real.exp (Real.log (N i)))⁻¹)
        {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
        (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
        {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
        (c : Realization ρ ν.toMeasure Q π Y (fun i => field S (probeUnit ν S p) (a i)))
        (d : Surface c hν hS ha hl hn hu hW (log_top hr) he),
      let g : Grid hν U (fun i => Real.log (N i)) := ⟨S,p,Q,a,hS,hp,ha,hl,he,log_top hr,hu⟩
      ∀ K : Column g, ∃ (I : Submodule ℂ (Hilbert hν (nested_le U hW) g.tends))
        (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) g.tends))),
        Forecast.Charged g c hn hW d I hI (log_ratio hr) K ∧
          ∀ {k B}, System (frame hν hW g.tends (realizes hν hu hW (log_top hr) d.heated I hI))
            (motion d.stage d.heated I hI) N k B →
            d.Separation c hν hS ha hl hn hu hW (log_top hr) he I hI hr) :
    ∃ M ≥ (0:ℝ), ∀ᶠ m in atTop, Samples hν hS p Q M m := by
  obtain ⟨_,hd,hc⟩ := hw.primary hν hS hp hQ
  have s := Equator.Rigid.Special.Interior.system hν hS hp hQ hd hc
  obtain ⟨T,hT,hspin⟩ := Traction.exists_stress_of_scales hν hS hp hQ hd s
  obtain ⟨Z,b,M,δ,ht⟩ := Traction.exists_templates_of_scales hν hS hp hQ hd s hT
  refine ⟨budget M,(budget_pos ht.size.2.2.1).le,?_⟩
  filter_upwards [Forecast.admissible] with m hm
  intro N hr a ha hl hn he
  obtain ⟨ρ,hρ,π,Y,c⟩ := exists_realization hS hl
  obtain ⟨U,W,hu,hW⟩ := grids
  obtain ⟨d⟩ := surface c hν hS ha hl hn hu hW (log_top hr) he hp hw
  let g : Grid hν U (fun i => Real.log (N i)) := ⟨S,p,Q,a,hS,hp,ha,hl,he,log_top hr,hu⟩
  let K : Column g := ⟨Equator.Law.dimension p Q,hd,s,T,hT,hspin,Z,b,M,δ,ht⟩
  obtain ⟨I,hI,hcharge,hsep⟩ := h hr ha hl hn he hu hW c d K
  exact ⟨ρ,hρ,π,Y,c,U,W,hu,hW,d,I,hI,
    Forecast.checked_contours g c hn hW d I hI (log_ratio hr) K hcharge hw hr
      (at_log hr he) hsep hf hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
