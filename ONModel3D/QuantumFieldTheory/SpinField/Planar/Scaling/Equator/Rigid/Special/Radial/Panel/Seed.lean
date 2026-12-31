module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Forms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.ComplexPhysical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar
import Mathlib.Tactic.Linarith

/-! The scalar contour and the shrinking cylinder are opposite
charges on the same lattice reading. First use this for the
physical positive contractions. -/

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
open Planar.Stress.WardFlux.Single (Killing)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Mobius (Table)
open Equator.Peak.Wall.Width (Reading)
open Vertical (Session)
open Flux (charge enlarge)
open scoped Topology InnerProductSpace ContDiff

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
local notation "A₀" => Axis.Purity.frame hν hW g.tends
  (realizes hν g.large hW g.speed d.heated I hI)
local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "N₀" => localNet hν (nested_le u hW) g.tends
local notation "P" => Thermal.Dose.Transport.Physical.upper hν hW g.tends
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le u hW) g.tends

variable (K : Column g) (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hM : 0 < M) (hX : Priced ↑u r X M)

local notation "E" => Forecast.physical g c hn hW d I hI hN K hb hr hM hX

@[expose] def Vanishing (V : Point 2 → Point 2) : Prop :=
  ∀ T : Point 2 → Planar.Stress.Tensor, Flux.Decays T →
    Tendsto (fun L => charge T V (enlarge L)) atTop (𝓝 0)

variable {V : Point 2 → Point 2}

include d in
set_option maxHeartbeats 900000 in
private theorem contour (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hlim : Vanishing V)
    {Λ : Table →ₗ[ℝ] ℝ} {A : H →L[ℂ] H} {x w : H}
    (h : Session K hW s t₀ (2*b) (4*a) Λ (A Ω) x Ω (A.adjoint w))
    (hd : Flux.Decays (Vertical.tensor K Λ))
    (hA : (Θ).act (A Ω) = A Ω) (hx : (Θ).act x = x) (hw : (Θ).act (A.adjoint w) = A.adjoint w)
    (hD : 32*b < D) (hs : 64*D < s) (ha : 40*a < s/100) (n : ℕ) :
    Complex.ofReal (charge (Vertical.tensor K Λ) V (enlarge D)) +
      boundary s (Cylinder.depth s n) (below hW K V s t₀ x A) (above hW K V s t₀ w A) = 0 := by
  have hb : 0 < 2*b := h.view.size
  have h₀ : 0 < D := by linarith only [hb,hD]
  have hh := Cylinder.decompose h₀ hs le_rfl (by linarith only [hb,hD] : 10*(2*b) < D)
    (by linarith only [ha] : 10*(4*a) < s/100) hV.continuous (hlim _ hd)
    (h.exterior hV hk) (fun _ => h.top hV hk) (fun _ => h.bottom hV hk) n
  have he := boundary_real (q := s) (d := Cylinder.depth s n)
    (F := below hW K V s t₀ x A) (G := above hW K V s t₀ w A)
    (f := Cylinder.below (Vertical.tensor K Λ) V s)
    (g := Cylinder.above (Vertical.tensor K Λ) V s)
    (fun τ hτ z i => coincide g c hn hW d K h hA hx hw V hτ.1
      (by linarith only [hτ.2,Cylinder.depth_le h.positive n,h.positive]) z i)
  rw [he,← Complex.ofReal_add,hh,Complex.ofReal_zero]

set_option maxHeartbeats 1200000 in
theorem seed (hpos : ∀ i, 0 < N i) (hD : 32*b < D) (hR : 2^14*D < R)
    (ha : 0 < a) (ha' : 40*a < s/100) (hs : s = R+R/2)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hlim : Vanishing V) {x : H}
    (hx : Reading A₀ N (E).j X (R/2) x)
    (hw : Reading A₀ N (E).j X s ((E).p (s-R/2) x)) :
    ∀ A ∈ Bright.contractions (N₀ (disc a)) P, ∀ n : ℕ,
      (E).outerCharge R D V ((E).p (R/2) (A Ω)) + boundary s (Cylinder.depth s n)
        (below hW K V s (R/2) x A) (above hW K V s (R/2) ((E).p (s-R/2) x) A) = 0 := by
  intro A hA n
  have hp : 0 < R := by linarith only [hD,hR,hb]
  obtain ⟨hv,hA',Λ,h,hd,hq⟩ := reading g c hn hW d I hI hN K hb hr hM hX hpos ha
    (by linarith only [hp,hs]) (by linarith only [hs])
    (by linarith only [hD,hR,hb]) ha' hx hw hA
  have him := Forecast.physical_outer_im g c hn hW d I hI hN K hb hr hM hX hD hR hV.continuous hv
  have he := hq R D (by linarith only [hp,hs]) hD hR V
  rw [show s-R = R/2 by linarith only [hs]] at he
  have he' : (E).outerCharge R D V ((E).p (R/2) (A Ω)) =
      Complex.ofReal (charge (Vertical.tensor K Λ) V (enlarge D)) := by
    apply Complex.ext
    · rw [Complex.ofReal_re,(E).outer_re hD hR hV.continuous,he]
    rw [Complex.ofReal_im,him]
  have h₁ : (Θ).act (A Ω) = A Ω := by
    obtain ⟨v,hv⟩ := hv
    rw [← hv]
    exact value_real d.heated I hI v
  have h₂ : (Θ).act x = x := by
    obtain ⟨v,hv,_⟩ := hx
    rw [← hv]
    exact value_real d.heated I hI v
  rw [he']
  exact contour g c hn hW d K hV hk hlim h hd h₁ h₂ hA' hD
    (by linarith only [hD,hR,hs,hb]) ha' n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
