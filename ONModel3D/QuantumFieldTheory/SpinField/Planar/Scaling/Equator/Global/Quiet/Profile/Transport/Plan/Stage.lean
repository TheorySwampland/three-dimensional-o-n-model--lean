module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plan.Station
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The polar transfer stays in the original visit. A common scalar estimate
from the trace pays the center reading at each intermediate radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

open Critical NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Insertion (expense Pricing)
variable {ν : State} {B : ℝ} {s : Scales} {c : Costs ν} {κ : Primitive.Control}
    {σ : ℝ} {D N : ℕ → ℝ}

open Insertion (Frame)
open Frame (Shell)
open Selection.Observation.Estimate.Discrete (Raw)
variable {Λ : Shell ν B κ} {Y : ℕ → Observable} {V : ℕ → Fin 3 → Observable}
    {U : ℕ → Raw} {J L A H C : ℝ}

open Rigid.Special.Final (Rates)
open Rigid.Special.Source (Room)
variable {δ δ₀ C₀ : ℝ} {a : Record ν B κ} {r₀ : Rates}

open Insertion (Edge Entries)
open Selection.Speed (spacing)
variable {F : Frame} {w j e u v : ℝ} {U₀ : Raw}
    {Y₀ : Observable} {V₀ : Fin 3 → Observable}
    {i : ℕ} {t ξ α : ℝ}

namespace Station

variable (h : Station a s i t α ξ Y₀ V₀ U₀) (hs : Arrangement s a.Λ C i)
include h hs

theorem scalar :
    (a.engine s i t Y₀ V₀ U₀).ScalarInput κ (s.hole i) (a.scalar s i) a.L a.polar := by
  have hv := h.layout
  have hp := s.small_rate.positive i
  have hu := s.hole_rate.positive i
  have hg := s.gate_rate.positive i
  have he : s.small i ≤ s.region i :=
    (a.c.needed_le hp le_rfl).2.trans h.resolution.space
  have hd : s.region i ≤ s.gate i := by
    unfold Scales.region
    exact div_le_self hg.le (by norm_num)
  have hb : s.small i ≤ s.gate i := he.trans hd
  have hw : s.gate i ≤ 1 := by linarith only [hs.nested,hs.marked,hp]
  have hl := h.localize (s.gate i) ⟨hb,hw⟩
  have hm := (hv.budget hs.unit).2.2
  obtain ⟨_,_,hx⟩ := h.sample
  refine ⟨hv.polar,hl.laws,?_,hs.marked,hs.nested,?_⟩
  · obtain ⟨W,O,τ,h₁,h₂,h₃⟩ := h.visit
    have hh := hl.laws.place
    have hc := (hl.prepared hx hb hm).scalar
    have hq : 128*s.gate i ≤ s.hole i/64 := by
      have hm := hs.split
      unfold Shell.δ at hm
      unfold Scales.gate
      linarith only [hm,hu]
    exact ⟨W,O,τ,a.g.price.free,hg,hh.fine,h.cubic,hx.scalar,hl.laws.entries,hx.scalar,hc.bounded,
      (hl.prepared hx hb hm).inner_scalar,hl.price.trans hm,h₁,h₂,hq,h₃⟩
  intro v hv
  have hv' := he.trans hv.1
  have hm' : v ≤ 1 := by linarith only [hv.2,hs.marked]
  exact ⟨_,(h.localize v ⟨hv',hm'⟩).prepared hx hv' hm⟩

theorem conclusion
    (h₁ : (a.engine s i t Y₀ V₀ U₀).denominatorCost +
      switchCost a.Λ.P a.Λ.T κ.cost α a.Λ.K (κ.c*s.deep i) ξ a.Λ.σ
        (s.size i) (s.hole i) ≤ 1/s.size i)
    (h₂ : markedCost (a.engine s i t Y₀ V₀ U₀) a.Λ α (a.budget s i) a.fee (s.hole i)
      (s.magnetic i) (C*s.hole i) a.exchange (a.scalar s i) a.L a.polar ≤ 1/s.size i)
    (w : Rigid.Special.Source.Lattice.Window) (hq : w.u = s.hole i)
    (hu : w.v = s.small i) (hr : w.a = C*s.hole i) (hL : w.L = s.window i) :
    Estimate (chart ν t (s.small i) Y₀ V₀) w B (s.size i) (s.deep i) (1/s.size i) := by
  obtain ⟨_,_,hw⟩ := h.sample
  exact (h.scope hs).estimate (h.scalar hs) hw hs.space w hq hu hr hL h₁ h₂

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
