module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Basis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface

/-! Use exactly the prescribed subsequence, which need not be monotone.
The same column and its diagonal schedule handle all priced inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux

open Critical NonGaussian MeasureTheory Filter
open Equator.Rigid.Special.Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Height.Transport (log_top grids)
open Planar.Recovery.Plane (exists_realization)
open Thermal.Dose.Transport.Physical.Mesh (surface)
open Stress.Fixed renaming Observable → Probe
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ} {j : ℕ → ℕ}

set_option maxHeartbeats 1000000 in
theorem contour_of_time (h : Uniqueness.Realizes ν S p u Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hU : (U : Filter ℕ) ≤ atTop)
    (hj : Tendsto j atTop atTop) (hTime : PhysicalTime hν) :
    ∃ (T : Fin 3 → ℕ → Probe) (C : ℝ), Contour U (u ∘ j) T C := by
  let N := u ∘ j
  let t := fun i => Real.log (N i)
  let a := fun i => reciprocal (u (j i)) (h.pos (j i))
  have ha : Vanishing a := (vanishing_reciprocal h.strict h.pos).comp hj
  have hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q) := h.limit.1.comp hj
  have hn := (cluster_competes hν hS hp h.cluster).1
  have ht : Tendsto t atTop atTop := (log_top h).comp hj
  have h₀ : Tendsto N U atTop := (h.strict.tendsto_atTop.comp hj).mono_left hU
  have hN (i : ℕ) : Real.exp (t i) = (N i:ℝ) := Real.exp_log (Nat.cast_pos.mpr (h.pos (j i)))
  have he (i : ℕ) : (a i).val = (Real.exp (t i))⁻¹ := by rw [hN]; rfl
  let g : Grid hν U t := ⟨S,p,Q,a,hS,hp,ha,hl,he,ht,hU⟩
  obtain ⟨ρ,hρ,π,Y,c⟩ := exists_realization hS hl
  obtain ⟨_,W,_,hW⟩ := grids
  obtain ⟨d⟩ := surface c hν hS ha hl hn hU hW ht he hp hw
  obtain ⟨_,hΔ,hc⟩ := hw.primary hν hS hp h.cluster
  have s := Equator.Rigid.Special.Interior.system hν hS hp h.cluster hΔ hc
  obtain ⟨T,hT,hspin⟩ := Traction.exists_stress_of_scales hν hS hp h.cluster hΔ s
  obtain ⟨Z,b,M,δ,hZ⟩ := Traction.exists_templates_of_scales hν hS hp h.cluster hΔ s hT
  let K : Column g := ⟨Equator.Law.dimension p Q,hΔ,s,T,hT,hspin,Z,b,M,δ,hZ⟩
  have hE : Exact U t N := .of_forall hN
  obtain ⟨e,hs⟩ := schedule K hE h₀
  exact ⟨column K e,hs.contour hE h₀ hc c hn hW d hTime⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux
end
