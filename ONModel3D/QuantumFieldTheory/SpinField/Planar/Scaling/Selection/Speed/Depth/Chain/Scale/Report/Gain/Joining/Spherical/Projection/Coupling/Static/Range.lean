module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Static.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Scale
import Mathlib.Tactic.Positivity

/-! Select a common pressure radius, prefix and final grid parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Static

open Filter
open Network Network.Flow
open Registration
open Pressure (Schedule Prefix Selected)
open Pressure.Grid.Orbit (Charge Budget coefficient)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {c D p δ γ σ : ℝ}
    {k b n : ℕ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {B R C Z : ℝ}

def price (M : Model F) (n : ℕ) (B : ℝ) :=
  Pressure.Grid.Last.price n (width_nonneg M) B

def volume (n pad : ℕ) := 8*(2*(n:ℝ))^3 + pad

structure Common (M : Model F) (b k n : ℕ) (c D p δ γ σ B : ℝ) where
  ready : Ready M b k c D p δ γ σ
  positive : 0 < n
  a : Schedule
  P : Prefix a
  Z : ℝ
  nonnegative : 0 ≤ Z
  pad : ℕ
  budget : Budget M b (width_nonneg M) k c D p δ γ a.L (price M n B) a.r Z pad P.C
  selected : Selected b 2 σ a.r (slope M b k c D δ) P.C (volume n pad) a.D 1 0 a P

def Common.resolution (h : Common M b k n c D p δ γ σ B) : Atlas.Resolution :=
  ⟨n,b,h.P.k,h.positive,h.ready.large⟩

theorem Ready.range (h : Ready M b k c D p δ γ σ) (hn : 0 < n) (hB : 0 ≤ B) :
    ∃ Z ≥ (0:ℝ), ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R ∧
    ∃ pad : ℕ, ∀ᶠ C : ℝ in atTop, 2 ≤ C ∧ ∀ D' eps : ℝ, 0 < eps →
      ∃ H : Common M b k n c D p δ γ σ B, H.Z = Z ∧ H.pad = pad ∧ H.a.r = R ∧
        H.P.C = C ∧ H.a.D = D' ∧ H.a.ε ≤ eps := by
  have hp : 0 ≤ price M n B := Pressure.Grid.Last.price_nonneg _ _ hB
  obtain ⟨s,hs,Z,hZ,hb⟩ := h.charge.budget hp
  have hi : ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R := self_mem_nhdsWithin
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hi,(eventually_le_nhds hs).filter_mono nhdsWithin_le_nhds] with R hR hu
  obtain ⟨pad,hC⟩ := hb R hR hu
  refine ⟨hR,pad,?_⟩
  filter_upwards [hC,eventually_ge_atTop (2:ℝ)] with C hC h₂
  refine ⟨h₂,fun D' eps he => ?_⟩
  obtain ⟨a,P,hε,hp⟩ := h.select R C (volume n pad) D' eps hR
    ((by norm_num : (0:ℝ) ≤ 2).trans h₂) (by unfold volume; positivity) he
  have hb' : Budget M b (width_nonneg M) k c D p δ γ a.L (price M n B) a.r Z pad P.C := by
    rw [hp.slope,hp.radius,hp.cost]
    exact hC
  have hh : Selected b 2 σ a.r (slope M b k c D δ) P.C (volume n pad) a.D 1 0 a P := by
    rw [hp.radius,hp.cost,hp.coefficient]
    exact hp
  exact ⟨⟨h,hn,a,P,Z,hZ,pad,hb',hh⟩,rfl,rfl,hp.radius,hp.cost,hp.coefficient,hε⟩

end Coupling.Static

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
