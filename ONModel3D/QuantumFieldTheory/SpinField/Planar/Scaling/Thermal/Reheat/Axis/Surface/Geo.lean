module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Spacetime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Moving
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical geometry on one thermal sequence. The cost of one
probe is fixed before rescaling: a single rectangle estimate on this
sequence suffices for the full family of length units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Filter Set Real MeasureTheory
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open Equator.Loop.Time
open Light (Index)
open Light.Ultra Light.Recover

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Geo (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ)
    (V : Ultrafilter Index) (G : Ground H) where
  hV : (V : Filter Index) ≤ Light.mesh U
  ht : Tendsto t U atTop
  K : Kinematics G
  T : Translation H
  hT : T.Covariant G.net.alg
  hτ : ∀ d, T.op d G.vacuum = G.vacuum
  R : RailMotion G.net G.vacuum 0
  hm : PlanarLocal (planeNet G.net)
  hr : PlanarRigid G.vacuum (planeNet G.net)
  hc : Notch.Compatible (planeNet G.net) G.net
  ho : Notch.Outer (planeNet G.net)
  W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer
  hw : W G.vacuum = vector V (state b)
  hl : ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Light.Patch,
    (∀ᶠ p in V, P.bits p ⊆ Light.Patch.total p) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V,
      ∀ a ∈ Lower.Contact.test t (fun _ => (1,0)) A p.1 p.2.1, ∀ b,
        ‖position (1,0) b - position (1,0) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
    Localized V W P (planeNet G.net A)
  he : Enlargement b G.vacuum (planeNet G.net) t V

variable {G : Ground H} {b : ℕ → Length.Band}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {C d : ℝ}

namespace Geo

variable (g : Geo b t U V G)

include g in
theorem pairs : Pairs b G.vacuum (planeNet G.net) t V :=
  pairs_of_fitted g.hV g.hm
    (fitted_localization g.ht g.hV g.hr ⟨g.W,g.hw,g.hl⟩)

variable [TopologicalSpace.SeparableSpace H] (a : Estimates b t U)

def source : Source G :=
  Source.of_estimates a g.hV g.ht g.K g.T g.hT g.hτ g.R g.hm g.hr g.hc g.ho
    g.W g.hw g.hl g.he

include g a

theorem spacetime (panels : Panels C d) (hu : (U : Filter ℕ) ≤ atTop)
    (hc : Contact.Calm b t) : Nonempty (Spacetime G) :=
  (g.source a).spacetime_of_calm panels hc a.price hu g.ht g.hV g.pairs g.he

theorem probes : ∃ Z ≥ (0:ℝ), ∀ s, Lower.ProbePrice (Lower.Scale.ground G s) Z := by
  obtain ⟨K,hK,hk⟩ := a.room.large (show (0:ℝ) < 1/16 by norm_num)
    (show (0:ℝ) < 1/256 by norm_num) (show (1:ℝ)/16 < 1/4 by norm_num)
    (show (1:ℝ)/256 < 1/4 by norm_num)
  refine ⟨K,hK,fun s w hw => ?_⟩
  have h₀ : 0 < w/4 := by positivity
  have h₁ : w/4 < w/2 := by linarith only [hw]
  apply Room.charge (w := w/16) (h := w/256) (a.price.shift s) g.hV (g.source a).unit
    (Lower.Scale.planar g.hm s) (Lower.Scale.rigid g.hr s)
    (Lower.Scale.circle ((g.source a).circles _ (exp_pos s))) (Lower.Scale.outer g.ho s)
    (g.pairs.shift s) (g.he.shift s)
    (by linarith only [hw]) (by linarith only [hw]) h₀ h₀ h₁ h₁
  have hh := Room.fee_shift (s := s) (r := w) (hk _ (mul_pos (exp_pos s) hw))
  simpa only [div_eq_mul_inv,one_mul] using hh

theorem moving (panels : Panels C d) (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ K ≥ (0:ℝ), Contact.Moving b t U K := by
  obtain ⟨Z,hZ,hp⟩ := g.probes a
  obtain ⟨K,hK,hm⟩ := Contact.moving.{u} (panels.strips b) hZ
  exact ⟨K,hK,hm (g.source a) hp a.price hu g.ht g.hV g.pairs g.he⟩

end Geo

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
