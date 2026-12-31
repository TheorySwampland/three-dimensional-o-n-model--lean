module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Disk
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar
import Mathlib.Tactic.Linarith

/-! A positive disk contraction specifies both vectors in the
outer slot of the two-plate experiment. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le localNet)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane (Realization)
open Planar.Stress.Fixed (Observable)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Detection.Mixing (Priced)
open Thermal.Exclusion.Detection.Physical.Calibration.Scale (vacuum)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Mobius (Table)
open Equator.Peak.Wall.Width (Reading)
open Forecast (physical physical_planes)
open Vertical (tensor Session)
open Flux (charge enlarge Decays)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)))
    {N r : ℕ → ℕ} {a b M s t₀ D R : ℝ} {X : ℕ → Observable}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))

local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "F" => fiber d.heated I hI
local notation "V" => value d.heated I hI
local notation "L" => motion d.stage d.heated I hI
local notation "A₀" => Axis.Purity.frame hν hW g.tends
  (realizes hν g.large hW g.speed d.heated I hI)
local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "N₀" => localNet hν (nested_le u hW) g.tends
local notation "P" => Thermal.Dose.Transport.Physical.upper hν hW g.tends
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le u hW) g.tends

variable (K : Column g) (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hM : 0 < M) (hX : Priced ↑u r X M)

local notation "E" => Forecast.physical g c hn hW d I hI hN K hb hr hM hX

set_option maxHeartbeats 1400000 in
theorem reading (hpos : ∀ i, 0 < N i) (ha : 0 < a) (hs : 0 < s) (he : s = 3*t₀)
    (hb' : 32*b ≤ t₀) (ha' : 40*a < s/100) {x w : H}
    (hx : Reading A₀ N (E).j X t₀ x) (hw : Reading A₀ N (E).j X s w)
    {A : H →L[ℂ] H} (hA : A ∈ Bright.contractions (N₀ (disc a)) P) :
    A Ω ∈ Set.range (E).j ∧ (Θ).act (A.adjoint w) = A.adjoint w ∧
    ∃ Λ : Table →ₗ[ℝ] ℝ, Session K hW s t₀ (2*b) (4*a) Λ (A Ω) x Ω (A.adjoint w) ∧
      Flux.Decays (Vertical.tensor K Λ) ∧ ∀ R D : ℝ, R ≤ s → 32*b < D → 2^14*D < R →
      ∀ W : Point 2 → Point 2, charge (Vertical.tensor K Λ) W (enlarge D) =
        charge ((E).response R (Fin.elim0 : Fin 0 → Mark) 0 ((E).p (s-R) (A Ω))) W (enlarge D) := by
  obtain ⟨z,rfl,hz⟩ := hx
  obtain ⟨y,rfl,hy⟩ := hw
  obtain ⟨T,hT,_,ht⟩ := Bright.label d.stage d.geometric d.heated I hI ha hA
  obtain ⟨l⟩ := prepare g c hn hW d I hI hN hpos ha hT
  obtain ⟨o,ho⟩ := d.vacuum c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale I hI
  have hv := d.vacuum_at c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale I hI ho a ha
  have ho' : (E).j ((L).L a o) = Ω :=
    Thermal.Exclusion.Detection.Physical.Calibration.Scale.vacuum d.stage d.heated I hI ho a
  have ht₁ : (E).j ((L).L a (T o)) = A Ω := (ht o).1.trans (congrArg A ho')
  have ht₂ : (E).j ((L).L a (T.adjoint ((L).L a⁻¹ y))) = A.adjoint ((E).j y) := by
    refine (ht ((L).L a⁻¹ y)).2.trans ?_
    rw [(L).product _ ha _ (inv_pos.mpr ha),mul_inv_cancel₀ ha.ne',(L).identity]
    rfl
  refine ⟨⟨_,ht₁⟩,?_,?_⟩
  · rw [← ht₂]
    exact value_real d.heated I hI _
  obtain ⟨Λ,hm,hf,hs'⟩ := Vertical.access g hW
    (j := value_embedding d.heated I hI) (realizes hν g.large hW g.speed d.heated I hI) K hN
    (physical_planes g c hn hW d I hI hN) d.stage.heats hb hr hM hX l ha hs he hb' ha' hv
    (x := z) (w := y) ⟨z,rfl,hz⟩ ⟨y,rfl,hy⟩
  refine ⟨Λ,?_,hf,?_⟩
  · change Session K hW s t₀ (2*b) (4*a) Λ
      ((E).j ((L).L a (T o))) ((E).j z) ((E).j ((L).L a o))
      ((E).j ((L).L a (T.adjoint ((L).L a⁻¹ y)))) at hs'
    rwa [ht₁,ht₂,ho'] at hs'
  intro R D hRs hD hR W
  rw [← ht₁]
  exact (E).slit_charge l hv ha hs hRs hm hD hR W

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
