module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Compare
import Mathlib.Tactic.Linarith

/-! At matched spacings each annular increment is priced on its own physical chart. The common intermediate increment has exactly zero discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric Filter
open Cap.Window (ring)
open Swap (Narrow Clearance)
open Refined.Congruence (Scene Priced spaced prices)
open Refined.Dyadic (step)
open Refined.Cell (envelope)
open Refined.Transverse (Circles)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {U : Motion H}
    {s s' u α b δ δ' i o a a' m r R R' η η' t t' : ℝ} {c : ℂ}
    {K K' : Finset (ℂ × ℝ)} {j k : ℕ}

local notation "T" => ring c i o
local notation "T'" => ring 0 (α*i) (α*o)
local notation "E" => ball c b
local notation "E'" => ball 0 (α*b)
local notation "P" => placed (planeNet G.net) s
local notation "P'" => placed (planeNet G.net) s'

variable [TopologicalSpace.SeparableSpace H]
    (h : Scene G x s u) (h' : Scene G (U x) s' u)
    (g : Pair (placed (planeNet G.net) s) u c b δ i o)
    (g' : Pair (placed (planeNet G.net) s') u 0 (α*b) δ' (α*i) (α*o))
    (hn : Narrow b i o) (hU : U G.vacuum = G.vacuum) (hα : 0 < α)
    (hc : ∀ A, IsOpen A → Bornology.IsBounded A →
      conjugate U (placed (planeNet G.net) s A) =
        placed (planeNet G.net) s' ((fun z => α • (z-c)) '' A))

include h h' g g' hn hU hα hc

theorem pair (hk : Dyadic.Original (envelope u) E K)
    (hk' : Dyadic.Original (envelope u) E' K') (hd : 2*a ≤ δ) (hd' : 2*a' ≤ δ')
    (hs : Clearance K c b false a m r R)
    (hs' : Clearance K' 0 (α*b) false a' (α*m) (α*r) R')
    (hp : Priced P x G.vacuum K E r R η)
    (hp' : Priced P' (U x) G.vacuum K' E' (α*r) R' η') :
    ∃ v w, Window.Sample P x G.vacuum u a E T v ∧
      Window.Sample P' (U x) G.vacuum u a' E' T' w ∧ |v-w| ≤ η+η' := by
  have hu : α*b < 2 := by simpa using g'.target.room
  obtain ⟨v,hv⟩ := Swap.install h g hn hd hk hs hp
  obtain ⟨w,hw⟩ := Swap.install h' g' (narrow hα hu hn) hd' hk' hs' hp'
  have he := motion hα hu hn hU hc (hs.pos.trans_le hs.second.1)
    (by linarith only [hs.first.2,hs.second.1])
    (by linarith only [hs'.first.2,hs'.second.1]) v w
  rw [he] at hv
  refine ⟨v.value,w.value,⟨v.ι,v.finite,v.dec,v.D,_,v.fixture.trimmed,rfl⟩,
    ⟨w.ι,w.finite,w.dec,w.D,_,w.fixture.trimmed,rfl⟩,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
