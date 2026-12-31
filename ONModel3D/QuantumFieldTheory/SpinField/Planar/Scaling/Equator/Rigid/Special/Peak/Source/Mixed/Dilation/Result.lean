module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Dilation.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Dilation.Plate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.WardSpecial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The full charge on a single central scalar is three times
the ordinary reading, on every sufficiently remote test plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Dilation

open Radial Radial.Forecast
open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Conformal)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Planar.Stress.Fixed (Observable)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Exclusion.Detection
open scoped Topology InnerProductSpace

open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Planar.Stress.WardFlux.Single (Killing)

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
    {N r : ℕ → ℕ} {b A : ℝ} {X : ℕ → Observable}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))

local notation "H₀" => Hilbert hν (nested_le u hW) g.tends

variable (K : Column g) (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < N i)

include hc hpos

variable (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hx : Mixing.Priced ↑u r X A)

local notation "E₀" => Radial.Forecast.physical g c hn hW d I hI hN K hb hr hA hx

local notation "η" => (Fin.elim0 : Fin 0 → Mark)

set_option maxHeartbeats 1400000 in
theorem charge_scalar {x : H₀}
    (h : Label (E₀).C (E₀).N (E₀).j (E₀).J (E₀).l (E₀).p (E₀).X 3 x)
    (D R : ℝ) (hD : 32*b < D) (hR : 2^14*D < R) (z : H₀) :
    charge ((E₀).response R η 0 z) id (enlarge D) =
      3 * (E₀).mixed R η 0 z := by
  have hp : 0 < R := by linarith only [hb,hD,hR]
  let q := R/10000
  have hq : 0 < q := by unfold q; positivity
  have he : 40*q < (R+R/2)/100 := by unfold q; linarith only [hp]
  have hg := physical_region g c hn hW d
  have ht := physical_tempered g c hn hW d
  have ho := (E₀).outer_continuous hD hR continuous_id
  have hd := (E₀).annular_dense hg ht hq (half_pos hp).le
  refine hd.induction ?_ (isClosed_eq ho (continuous_const.mul ((E₀).mixed R η 0).continuous)) z
  rintro _ ⟨B,hB,rfl⟩
  have hu := hB.direct hg
  have hc' := Panel.identify g c hn hW d I hI hN K hb hr hA hx hpos hD hR hq he rfl
    contDiff_id Killing.dilation (fun _ h => linear_limit h continuous_id (fun _ _ _ => rfl)) hu
    (fun y hy => weight_dilation c hn hW d K hc hq (by positivity : 0 < 16/q)
      (by linarith only [hp,he] : 2*q ≤ R+R/2) hB hy (R+R/2))
  have h₁ : 32*b ≤ R := by linarith only [hb,hD,hR]
  have h₂ : 256*b < R := by linarith only [hb,hD,hR]
  obtain ⟨w,hw,_⟩ := (E₀).planes.reads hb hr hA hx h₁
  have hΩ := fixed_orbit hg.fixed
  have hf := (hg.toRelations.axis_derivatives
    (((hB.joint hg).vector hg).differentiableAt (by simp))).2.1
  have hm := slope (E₀) ht.clock h h₁
    (show R < R+R/2 by linarith only [hp]) hw (smooth_orbit hu hΩ) hf
  rw [show R+R/2-R = R/2 by ring] at hm
  refine hc'.trans ?_
  rw [(E₀).empty h₂ η 0 hw,(E₀).empty h₂ η 0 hw]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Dilation
end
