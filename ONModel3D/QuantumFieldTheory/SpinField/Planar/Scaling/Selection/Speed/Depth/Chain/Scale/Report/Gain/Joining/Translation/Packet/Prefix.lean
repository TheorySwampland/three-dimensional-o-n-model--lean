module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Pair
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The continuation of a launched reading restricted to the first common layers, with its actual terminal functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T₀ : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Filter
open Attach (Launch)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {s : ℝ} {F : Test A} {x : Launch T F s b c ℓ a} {y : Launch T' F s b c ℓ a}
    {R : Register Site} {W : Finset Site} {φ ψ : Finset Site → Leaf}

structure Prefix (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (R : Register Site)
    (n k : ℕ) (x : Launch T F s b c ℓ a) (φ : Finset Site → Leaf) : Prop where
  positive : 0 ≤ H
  beginAt : U 1 = T.zone
  initial : x.grid = grid T.zone positive
  roots : x.register.current 0 = R.current 0
  regular : ∀ W ∈ x.active k, Regular m H U 1 (root m (R.current 0) W)
    (remaining T positive R W) n (φ W) 0
  agree : ∀ W ∈ x.active k, x.g W =ᶠ[𝓝 0] series m H U 1 (root m (R.current 0) W)
    (remaining T positive R W) (φ W) n

theorem Prefix.jet_eq (h : Prefix m H U R n k x φ) (hw : W ∈ x.active k) (j : ℕ) :
    jet (x.g W) j = jet (series m H U 1 (root m (R.current 0) W)
      (remaining T h.positive R W) (φ W) n) j := by
  rw [jet,jet,coeff,coeff,((h.agree W hw).iteratedDeriv j).eq_of_nhds]

theorem Prefix.initial_shared (h : Prefix m H U R n k x φ)
    (h' : Prefix m H U' R n k y ψ)
    (h₁ : contains T.zone (width m*B + radius m H k))
    (h₂ : contains T'.zone (width m*B + radius m H k))
    (hm : inside (root m (R.current 0) W) B) :
    Shared m H k (labels H U 1) (labels H U' 1) (root m (R.current 0) W)
      (remaining T h.positive R W) (remaining T' h.positive R W) := by
  rw [labels,labels,h.beginAt,h'.beginAt]
  exact first_shared h.positive _ _ ((fringe_inside hm m H k).subset h₁)
    ((fringe_inside hm m H k).subset h₂)

theorem Prefix.inside (h : Prefix m H U R n k x φ)
    (geo : Geometry m H r u δ) (hw : W ∈ x.active k)
    (hm : inside (R.current 0) B) (hb : (k+1:ℝ)*H ≤ B) (hb' : (m:ℝ) ≤ B) :
    Packet.inside (root m (R.current 0) W) B := by
  obtain ⟨hw,hk⟩ := mem_filter.mp hw
  rw [Launch.terms,h.initial] at hw
  rw [← h.roots]
  exact root_inside geo (by rw [h.roots]; exact hm) hb hb' hw hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
