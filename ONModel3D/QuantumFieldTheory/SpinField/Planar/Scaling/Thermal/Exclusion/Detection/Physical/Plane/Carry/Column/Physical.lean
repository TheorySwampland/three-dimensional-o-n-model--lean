module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Conserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Plate.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Charged
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The stress column is fixed before choosing a priced central variable
or a shell. Only the central variable's starting aperture depends on them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Conformal)
open Equator.Rigid.Special.Axis.Purity.Insert (Grid Column)
open Equator.Rigid.Special.Radial
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Strong.Mesh (field)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (enlarge)
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (steps)
open Stress.Fixed renaming Observable → Probe
open Delete.Exterior (radius_limit)
open scoped Topology

local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def PhysicalTime (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y (fun i => field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le U hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) g.tends)))
    {N : ℕ → ℕ} (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) U (𝓝 1))
    (K : Column g), Conformal (Equator.Magnetic.kernel g.Q) K.Δ →
    ∀ {r : ℕ → ℕ} {b A : ℝ} {X : ℕ → Probe}
      (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) U (𝓝 b))
      (hA : 0 < A) (hx : Mixing.Priced ↑U r X A) (D R : ℝ), 32*b < D → 2^14*D < R →
      TimeLaw (Forecast.physical g c hn hW d I hI hN K hb hr hA hx) R (enlarge D)

variable {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} {K : Column g}
    {N : ℕ → ℕ} {e : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
theorem Schedule.contour (h : Schedule K N e) (hN : Exact U t N)
    (h₀ : Tendsto N U atTop) (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y (fun i => field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (hw : PhysicalTime hν) :
    ∃ C, Contour U N (column K e) C := by
  have hratio : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) U (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN] with i hi
    rw [← hi,div_self (Real.exp_pos _).ne']
  let I : Submodule ℂ (Hilbert hν (nested_le U hW) g.tends) := ⊤
  have hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) g.tends)) := isClosed_univ
  obtain ⟨C,hC,ht⟩ := h.widths h₀
  refine ⟨C,hC,ht,h.conserved h₀,fun X hx => ?_⟩
  obtain ⟨L,hL,hf⟩ := annular_enlarge
  refine ⟨L,hL,2^16,by positivity,Eventually.frequently ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
  let R := (2:ℝ)^16*s
  have hs₀ := hs.1
  have hR : 64*s < R := by unfold R; linarith only [hs₀]
  obtain ⟨n,hn'⟩ := aperture_small (show 0 < s/10000 by positivity)
  have hb := aperture_pos n
  have hr := radius_limit h₀ hb
  obtain ⟨p,A,hA,hp⟩ := hx
  have hA' : 0 < A/(aperture n)^p := by positivity
  have hx' : Mixing.Priced (U : Filter ℕ) (fun i => ⌊aperture n*N i⌋₊) X (A/(aperture n)^p) := by
    filter_upwards [hp _ hb (aperture_le n)] with i hi
    exact ⟨hi.1,hi.2.1,(le_div_iff₀' (by positivity : 0 < (aperture n)^p)).mpr hi.2.2⟩
  have hy : Price (U : Filter ℕ) N (aperture n) 0 (A/(aperture n)^p) X := by
    simpa only [Price,Mixing.Priced,pow_zero,one_mul] using hx'
  let E := Forecast.physical g c hn hW d I hI hratio K hb hr hA' hx'
  have z : Session E s R (column K e) :=
    ⟨hs₀,hn'.le,hR,h.captured hN h₀ hn'.le hA' hy⟩
  have hw' : TimeLaw E R (enlarge (s/4)) :=
    hw g c hn hW d I hI hratio K hc hb hr hA' hx' _ _
      (by linarith only [hs₀,hn']) (by unfold R; linarith only [hs₀])
  exact ⟨_,hf s hs₀,R,⟨by linarith only [hR,hs₀],le_rfl⟩,
    z.invisible (hf s hs₀) hs.2 (Forecast.physical_clock g c hn hW d) hw' hL hC
      ⟨p,A,hA,hp⟩ ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux
end
