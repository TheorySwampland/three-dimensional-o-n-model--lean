module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Reality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Local

/-! For the physical energy density it suffices to check the jump on
single letters, Euclidean dilation and symmetry under the stabilizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian
open Axis.Purity.Insert (Grid Column germ)
open Axis.Probe (Letter Traces)
open Equator.Loop.Time
open Light.Plane (nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j j_heat j_vacuum)
open Planar.Recovery.Plane.Cone.Physical (translation)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π Y (Element.sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {M : MomentFamily 2} {hm : RepresentsMoments g.Q M}

local notation "v₀" => nested_le U hW
local notation "Ω" => origin hν v₀ g.tends
local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale
local notation "G₀" => Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)
local notation "κ" => (fun a : ℝ => Light.Plane.time hν v₀ g.tends ((a:ℂ)*Complex.I))

open Axis.Dilation (Space Speed Dilates dilation)
open Axis.Purity.Insert (germ_local germ_real germ_conserved)

local notation "H" => Hilbert hν v₀ g.tends
local notation "N" => localNet hν v₀ g.tends
local notation "T₀" => translation hν hW g.tends

def Jump (X : Column g) (T : Traces hm) : Prop :=
  ∀ b, ∃ w > 0, Passage.PlaneLaw (germ hW X) (J₀).toContinuousLinearMap
    (actor J₀ T b) {x | Positive T x} w

theorem charge (X : Column g) {T : Traces hm} (hjump : Jump hW r hn X T)
    {V : ℝ → Motion H} (hV : Space G₀ T₀ V)
    (h : Speed G₀ T₀) (hD : Dilates G₀ T₀ (dilation h.future))
    (hs : ∀ k a, 0 < a → Symmetric N J₀ ((germ hW X).op k a a))
    (hscale : ∀ s k a, 0 < a → ∀ v, dilation h.future s ((germ hW X).op k a a v) =
      Real.exp s^3 • (germ hW X).op k (Real.exp s * a) (Real.exp s * a) (dilation h.future s v))
    {b : ℝ} (hb : 0 < b) {A : H →L[ℂ] H}
    (hA : A ∈ smooth (time R₀) ((G₀).net.alg (near b))) (v : orbit (time R₀)) :
    derive (time R₀) A v =
      ((germ hW X).heated (travel_shift T₀) (plane_commute hν hW g.tends)).field
        (plane_clock hν hW g.tends) (window b hb) ⟨A v,smooth_orbit hA v.property⟩ -
      A (((germ hW X).heated (travel_shift T₀) (plane_commute hν hW g.tends)).field
        (plane_clock hν hW g.tends) (window b hb) v) := by
  refine ground_of_normalized r hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale g.probe
    hV h hD (germ hW X) (germ_conserved hW X) (germ_local hW X) (germ_real hW X)
    hs hscale (fun _ d hO => ?_) hb hA v
  exact normalized J₀ r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale
    g.probe g.cluster T (fun _ ha u =>
      (j_heat r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale ha u).symm)
    (j_vacuum r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale)
    (fun _ ha => Light.Plane.time_origin hν v₀ g.tends (by simpa using ha.le))
    _ _ _ _ (germ_conserved hW X) (germ_local hW X) (germ_real hW X) rfl
    (plane_symm hν hW g.tends) hO d (local_trace hW r hn T) hjump

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic
