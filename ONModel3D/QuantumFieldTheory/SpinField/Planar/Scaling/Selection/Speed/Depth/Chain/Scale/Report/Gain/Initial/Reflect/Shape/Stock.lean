module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Physics
import Mathlib.Tactic.Linarith

/-! The analytic estimates at one distance, uniform over all the physical and stationary layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Shape

open Filter Readout Stage
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {K n i m M N B a b : ℕ} {j k : Fin (K^2+1)} {v : Parameters}
    {x : Grid K n} {g y u c d : ℝ}

open Real (log exp)
open Trace (Poly close_to_zero log_large)
open Recovery.Layer.Band.Tree (extent width_extent)
open NonGaussian MeasureTheory Stress.Fixed

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Physics} {ε : ℝ} {s : Request P B y u ε} {r₀ : ℕ}

structure Stock (A : Type) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Physics} {B : ℕ} {y u ε : ℝ} (s : Request P B y u ε) (r₀ : ℕ) (d : ℝ) : Prop where
  rates : Rates P.b P.gain (allowance B) (extra s.K B) s.c P.κ P.H P.W P.cost d (4*radius d)
  shell : ∀ {U : ℝ}, 0 ≤ U → ∀ {r h L : ℕ} {X : Observable}, r₀ ≤ r →
    2*r ≤ h → h ≤ L → (h:ℝ)/L ≤ d^s.c → Wall.Local 0 r X → (∀ σ, X σ ≤ 1) →
    Shell.mirror P.ν X h ≤ d^(6*P.gain)*U + d^(allowance B/3) →
    Wall.cost 0 L X ≤ d^(5*P.gain)*U + d^(allowance B/4)
  control : Readout.Control A P.ν s.c P.cost r₀ d
  budget : Mirror.Budget s.K P.b d P.gain (allowance B) (2*P.cost) s.ζ
  volume : ((box (4*radius d)).card:ℝ) ≤ P.cost*d^(-(1/10:ℝ))
  small : d ≤ 1/4
  ratio : d^(5*P.gain) ≤ 1/2

namespace Stock

variable (h : Stock A s r₀ d) {z : Grid s.K s.n}

def params : Parameters :=
  ⟨P.ν,P.b,P.gain,allowance B,extra s.K B,s.c,P.κ,P.H,P.W,P.cost,d,4*radius d,r₀,
    P.free,P.cuts,h.rates,h.shell⟩

theorem board (hq : Ground z P.gain y u s.c d m)
    (hl : d^(-(1/5000:ℝ)) ≤ width M) (hw : (width M:ℝ) ≤ d^(-(1/2500:ℝ))) :
    Board z h.params m M (radius d) :=
  Ground.board (v := h.params) hq rfl hl hw

theorem plan (hb : Board z h.params m M (radius d)) :
    Plan A h.params s.K m z.small (cutoff B d) s.ζ :=
  ⟨h.control,h.budget,(cutoff_exp B h.rates.pos).le,h.volume,h.small.trans (by norm_num),
    s.count,le_max_right _ _,z.wide hb.localize,hb.clear⟩

def course (hb : Board z h.params m M (radius d)) :
    Course h.params s.K B M s.n m (2*radius d) z.small (8*radius d) s.ζ :=
  hb.course s.order rfl s.long s.drop s.reaches h.small h.ratio

end Stock

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
