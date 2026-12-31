module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed small wall suffices for every generator at the scalar.
The auxiliary radius can shrink with the cutoff, leaving only physical data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Equator.Peak.Wall (terminal)
open Equator.Peak.Wall.Width (Reading)
open scoped Topology InnerProductSpace
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Delete.Exterior (System)
open WallFilter.Cone (fall)
open UniqueCFT.Entropy.Pressure (heat)
open Critical.Interaction (Conformal)

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Z : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Z
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)))
    (K : Column g) {X : ℕ → Observable}

local notation "J₀" => inversion d.speed
local notation "l₀" => scaling d.speed
local notation "p₀" => heat d.space.clock
local notation "C₀" => Axis.Purity.frame hν hW g.tends (realizes hν g.large hW g.speed d.heated I hI)
local notation "j₀" => value_embedding d.heated I hI
local notation "S₀" => motion d.stage d.heated I hI
local notation "H₀" => Hilbert hν (nested_le u hW) g.tends

open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Radial.Forecast (physical)

open Insertion (axisPoint)
local notation "jet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem unit_angular (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < terminal (t i)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) (A : Table u ν t X)
    {k : ℕ} {B₀ : ℝ} (hs : System C₀ S₀ (terminal ∘ t) k B₀)
    {m : ℕ} (v : Fin m → Symbol) {z : Config 2 m}
    (hz : z ∈ slice m) (h : ∀ j, ‖z j - axisPoint 1‖ < 1/128)
    {D : ℝ} (hD : 0 < D) (hR : 2^14*D < 1) :
    UnitLaw K hx A v D z ∧ ∀ i : Fin 3, i ≠ 2 →
      charge (Probe.field K hx (Fin.cons none v) (Fin.cons 0 z)) (Probe.angular 2 i)
        (enlarge D) = 0 := by
  obtain ⟨M,hM,hx'⟩ := hx.price
  let b := D/64
  have hb : 0 < b := by dsimp [b]; linarith only [hD]
  have hb' : 32*b < D := by dsimp [b]; linarith only [hD]
  have hr := Thermal.Exclusion.Delete.Exterior.radius_limit
    (Peak.Wall.tendsto_terminal.comp g.tends) hb
  have ha := div_pos hM (pow_pos hb 3)
  have hX := hx' b hb
  let E := Radial.Forecast.physical g c hn hW d I hI (Source.Flux.Pole.step g) K hb hr ha hX
  have he : Far.Aligned E K X := ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  obtain ⟨Y,y,p,B,hy,hp,hB,hprice,hm⟩ := Far.recover E K hx v A hP he hz h hb' hR
  refine ⟨unit_law g c hn hW d I hI K hc hpos hP hx A hs v hb hr ha hX hb' hR hm,?_⟩
  intro i hi
  exact (hm.flux _).trans (Angular.rotate g c hn hW d I hI K hc hpos hP hx hs hb hr ha hX
    D 1 hb' hR hy (by norm_num : (0:ℝ) < 1/128) hp hB hprice (by norm_num) i hi)

set_option maxHeartbeats 700000 in
theorem full (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < terminal (t i)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) (A : Table u ν t X)
    {k : ℕ} {B₀ : ℝ} (hs : System C₀ S₀ (terminal ∘ t) k B₀) : Full K A hx := by
  intro m v z hz h
  have hu {D : ℝ} := unit_angular g c hn hW d I hI K hc hpos hP hx A hs v hz h (D := D)
  have hw : ∀ᶠ D in 𝓝[>] (0:ℝ), 0 < D ∧ 2^14*D < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2^14)] with D hD
    exact ⟨hD.1,by linarith only [hD.2]⟩
  refine ⟨hw.mono fun _ hD => (hu hD.1 hD.2).1.time,
    hw.mono fun _ hD => (hu hD.1 hD.2).1.scale,?_,
    hw.mono fun _ hD => (hu hD.1 hD.2).1.special⟩
  exact fun i hi => hw.mono fun _ hD => (hu hD.1 hD.2).2 i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
