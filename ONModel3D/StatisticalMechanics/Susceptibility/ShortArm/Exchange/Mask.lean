module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit.Integral
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Exit

/-! Only components reaching the terminal wall are turned. Every interior
spin is protected, so tests of those spins are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange

open ExternalField (Profile action)
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open FixedCenter.Large.Sign (flip flip_hidden flip_other unit abs_unit)
open ShortArm.Flag (Bond axis)

open Orbit (turn)
open ShortArm.Flag (hit conn)

variable {N : ℕ+} {R r : ℕ} {D : Finset Bond}

open Classical in
def fixed (R r : ℕ) (D : Finset Bond) : Finset Site :=
  (box R).filter fun x => x ∈ box r ∨ ¬ hit D x (Wire.wall R)

theorem fixed_iff (x : ↥(box R)) : x.val ∈ fixed R r D ↔
    x.val ∈ box r ∨ ¬ hit D x.val (Wire.wall R) := by
  classical
  rw [fixed, Finset.mem_filter, and_iff_right x.property]

theorem turn_inside (ε : ↥(box R) → ℤˣ) (x : ↥(box R)) (hx : x.val ∈ box r) :
    turn (fixed R r D) D ε x = 1 :=
  Orbit.turn_in D ε ((fixed_iff x).mpr (.inl hx))

theorem turn_miss (ε : ↥(box R) → ℤˣ) (x : ↥(box R)) (hx : ¬ hit D x.val (Wire.wall R)) :
    turn (fixed R r D) D ε x = 1 :=
  Orbit.turn_in D ε ((fixed_iff x).mpr (.inr hx))

theorem turn_conn (ε : ↥(box R) → ℤˣ) (x y : ↥(box R)) (hx : x.val ∉ box r)
    (hy : y.val ∉ box r) (h : conn D x.val y.val) :
    turn (fixed R r D) D ε x = turn (fixed R r D) D ε y := by
  by_cases hhit : hit D x.val (Wire.wall R)
  · have hy' := Flag.hit_of_conn (Flag.conn_symm h) hhit
    apply Orbit.turn_eq ε _ _ h
    · exact fun h' => ((fixed_iff x).mp h').elim hx (fun hn => hn hhit)
    · exact fun h' => ((fixed_iff y).mp h').elim hy (fun hn => hn hy')
  rw [turn_miss ε x hhit, turn_miss ε y fun hy' => hhit (Flag.hit_of_conn h hy')]

theorem turn_wall (hr : r < R) (ε : ↥(box R) → ℤˣ) (x : ↥(box R)) (hx : rad x.val = R) :
    turn (fixed R r D) D ε x = ε (Component.rep D x) := by
  refine Orbit.turn_out D ε fun h => ?_
  rcases (fixed_iff x).mp h with hi | hn
  · exact hr.not_ge (hx ▸ mem_box_iff.mp hi)
  exact hn (Flag.hit_of_mem D (Flag.mem_wall.mpr hx))

theorem test_fixed (a : Fin N) (D : Finset Bond) (ε : ↥(box R) → ℤˣ)
    (σ : Pattern N (box R)) {F : Pattern N (box R) → ℝ} (hF : Cut.Inside (box r) F) :
    F (flip a (turn (fixed R r D) D ε) σ) = F σ := by
  apply hF
  intro x hx
  exact Orbit.flip_in a D ε σ ((fixed_iff x).mpr (.inl hx))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange
end
