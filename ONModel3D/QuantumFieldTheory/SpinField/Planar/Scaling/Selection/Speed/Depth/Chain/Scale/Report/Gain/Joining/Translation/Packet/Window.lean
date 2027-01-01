module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Verify the microscopic chart agreement criterion by enclosing a single enlarged window of child cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

variable {A : Type} [MeasurableSpace A] {U U' : Tilt A} {V Z : Finset Site}
    {R : Register Site} {x y : Site} {j k : ℕ} {B : ℝ}

open Attach (Launch)

variable [Fintype A] [Nonempty A] {s b c : ℝ} {ℓ a : ℕ} {f : Test A}

theorem chart (geo : Geometry m H r u δ)
    {x : Launch U f s b c ℓ a} {z : Launch U' f s b c ℓ a}
    (hx : x.grid = grid U.zone geo.positive.le) (hz : z.grid = grid U'.zone geo.positive.le)
    (hr : z.register.current 0 = x.register.current 0)
    (hm : inside (x.register.current 0) B) (hb : (k+1:ℝ)*H ≤ B)
    (hu : contains U'.zone (width m*B + radius m H k)) :
    Launch.Common x z k (near H (x.register.current 0)) := by
  have hp := (mul_nonneg (by positivity : 0 ≤ (k+1:ℝ)) geo.positive.le).trans hb
  have hi (i : Site) (h : i ∈ near H (x.register.current 0) k) : i ∈ U'.zone :=
    hu i ((near_norm h hm hb).trans (by
      linarith only [mul_le_mul_of_nonneg_right geo.broad hp,hp,
        Nat.cast_nonneg (α := ℝ) (radius m H k)]))
  refine ⟨near_mono geo.positive.le _,?_,?_,fun i h _ => hi i h,?_,?_⟩
  · rw [Launch.roots,hx]
    exact near_first ..
  · intro j _ i h
    rw [Launch.links,hx]
    exact near_next _ _ h
  · intro i h he
    rw [Launch.roots,hx,grid_hit] at he
    rw [Launch.roots,hz,hr,grid_hit]
    exact ⟨hi i h,he.2⟩
  intro i _ j h he
  rw [Launch.links,hx,grid_link] at he
  rw [Launch.links,hz,grid_link]
  exact ⟨hi j h,he.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
