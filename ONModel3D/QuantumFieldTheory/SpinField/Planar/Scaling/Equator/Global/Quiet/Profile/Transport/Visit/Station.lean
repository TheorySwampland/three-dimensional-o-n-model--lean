module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Visit.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Visit.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Visit.Contact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose one set of prices for the visit and then verify all physical fields
of the finite station along the same tail of the sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Visit

open Filter Real Set
open Critical NonGaussian MeasureTheory Stress.Fixed
open Peak Peak.Curvature
open Rigid.Special.Final (Scene Rates)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw vector)
open Insertion (Frame Entries)
open Frame (Shell)
open Growth (Scales Record Layout Station Reserve)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {x : Scene hν hS hp} {z : ℕ → Sample} {s : Scales}
    {B K J C L A α : ℝ} {i : ℕ}

namespace Track

variable (h : Track x z s)
include h

set_option maxHeartbeats 1200000 in
theorem sample (hB : 0 ≤ B) (c : Costs ν) (Λ : Shell ν B x.initial.g)
    {P : ℝ} {k n : ℕ} (hc : Screening ν P C k n)
    (hr : Reserve s c x.initial.g P Λ.σ) :
    ∃ a : Record ν B x.initial.g, a.Rates s ∧
      ∀ᶠ i in atTop, Station a s i (time z i) (amount x z i) (z i).ν
        (scalarAt x z i) (vectorAt x z i) (tensorAt x z i) := by
  obtain ⟨g⟩ := gauge hν hB
  obtain ⟨A,hA,he,hm⟩ := Growth.gradients
  obtain ⟨H,hH⟩ := slope hν
  obtain ⟨Z,m,hZ⟩ := Shield.separation ν
  obtain ⟨D,hD⟩ := polar_price x.initial.g
  obtain ⟨L,_,hL⟩ := h.laws c
  obtain ⟨J,_,hJ⟩ := h.entries c
  obtain ⟨K,_,hK⟩ := h.move
  obtain ⟨T,hT⟩ := h.outer
  obtain ⟨Q,_,hQ⟩ := h.exchange Λ
  obtain ⟨W,hW,hw,hs,hu⟩ := Growth.max_fee Λ L (x.sampleTest.B+2)
  let a := Growth.make g c Λ L K J A H P C T k n m Z W D Q
  have hl : Layout a :=
    ⟨hB,hA,he,hm,hH,hZ,hc,hD,hW,hw,hs,le_max_left ..,le_max_right ..⟩
  refine ⟨a,hr,?_⟩
  filter_upwards [Growth.resolution a s h.resolution,hL,hJ,hK,hT,h.amount_le,h.pairs Λ,hQ]
    with i hv h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨hl,hv,h₁,h₂,h₃,h₄.2,h₅.2.trans hu,h₆.1,h₇,h₄.1,
    Rigid.Special.Final.series ν S p,x.initial.U,x.initial.τ,x.initial.family.access,h₆.2⟩

set_option maxHeartbeats 900000 in
theorem estimate (hB : 0 ≤ B) (c : Costs ν) (Λ : Shell ν B x.initial.g)
    {P : ℝ} {k n : ℕ} (hc : Screening ν P C k n)
    (hr : Reserve s c x.initial.g P Λ.σ) {l : ℝ} (hl : 8 ≤ l) (j : ℝ) :
    ∀ᶠ i in atTop, Estimate (current x z s i)
      (Rigid.Special.Source.Lattice.Window.shrink s.q s.b s.w j l (s.deep i))
      B (s.size i) (s.deep i) (1/s.size i) := by
  obtain ⟨a,hs,ha⟩ := h.sample hB c Λ hc hr
  exact a.pass s hs h.resolution h.amount_pay h.rate ha hl j

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Visit
end
