module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Centre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Forecast
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.WardSpecial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Dimension
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Basis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster

/-! A single primary law gives all terminal models on its
realizing sequences. No measurement of the other cluster laws
is needed in this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Peak.Wall (terminal)
open Peak.Wall.Width (Model)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane (exists_realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Dose.Transport.Physical (fiber motion value realizes)
open Thermal.Dose.Transport.Physical.Mesh (of_primary)
open Selection.Speed (spacing)
open UniqueCFT.Entropy.Pressure (heat)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {s : ℕ → ℝ} {U : Ultrafilter ℕ}

set_option maxHeartbeats 1400000 in
theorem width (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : Tendsto s atTop atTop) (hQ : Q ∈ primaryLaws ν S p)
    (hl : Tendsto ((law ν S (probeUnit ν S p) ∘ spacing) ∘ s) atTop (𝓝 Q))
    (hu : (U : Filter ℕ) ≤ atTop) : Nonempty (Model U (terminal ∘ s)) := by
  have ha : Vanishing (spacing ∘ s) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hs
  have he (i : ℕ) : ((spacing ∘ s) i).val = (Real.exp (s i))⁻¹ := Real.exp_neg _
  have hn := (cluster_competes hν hS hp hQ.1).1
  obtain ⟨Δ,hΔ,hc⟩ := hQ.2
  obtain ⟨ρ,hρ,π,Y,c⟩ := exists_realization (a := spacing ∘ s) (z := probeUnit ν S p) hS hl
  obtain ⟨_,W,_,hW⟩ := Selection.Network.Height.Transport.grids
  obtain ⟨d⟩ := of_primary c hν hS ha hl hn hu hW hs he hp hΔ hc
  let g : Grid hν U s := ⟨S,p,Q,spacing ∘ s,hS,hp,ha,hl,he,hs,hu⟩
  obtain ⟨K⟩ := Column.of_scales g hΔ (Interior.system hν hS hp hQ.1 hΔ hc)
  have hc' : Conformal (Magnetic.kernel g.Q) K.Δ := by
    rw [← Law.dimension_eq hν hS hp hQ.1 K.scales,Law.dimension_eq hν hS hp hQ.1 hΔ]
    exact hc
  let I : Submodule ℂ (Hilbert hν (nested_le U hW) g.tends) := ⊤
  have hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) g.tends)) := isClosed_univ
  obtain ⟨hM,N,hpos,hMN,hN⟩ := terminal_size (hs.mono_left hu)
  have hcharge := Radial.Forecast.charged_of_physical g c hn hW d I hI hN K hc' hpos
  obtain ⟨A,_,hA⟩ := Radial.Forecast.system_of_charged g c hn hW d I hI hN K hcharge
  obtain ⟨k,hk⟩ := hA.exists
  exact ⟨{ P := fiber d.heated I hI
           H := Hilbert hν (nested_le U hW) g.tends
           C := Axis.Purity.frame hν hW g.tends (realizes hν hu hW hs d.heated I hI)
           S := motion d.stage d.heated I hI
           j := value d.heated I hI
           J := Thermal.Dose.Transport.Physical.inversion d.speed
           l := Thermal.Dose.Transport.Physical.scaling d.speed
           p := heat d.space.clock
           k := k
           A := A
           evolution := Peak.Wall.Width.physical_evolution c hν hS ha hl hn hu hW hs he
             d.space d.speed d.stage d.heated I hI hM
           system := system_eq hk hMN }⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
