module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Index
import Mathlib.Tactic.Linarith

/-! At the Gaussian cutoff both normalized probes approximate the
same exact inverse row uniformly on the full modular interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe

open Filter Set
open Real (exp log)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation expect expect_apply anti)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open Thermal.Dose.Transport.Physical (Stage Heats Heated radial unitRadial disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open scoped Topology InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A D : VonNeumannAlgebra H} {P : Set H}
    {Ω x y z : H} {J C : Conjugation H} {l : Flow (Motion H)}
    {p : ℝ → H →L[ℂ] H} {r t K B d ε : ℝ} {N : ℕ}

open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (disk)
open Boost.Collar (gap)

variable {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    (hs : Space G T V) (h : Speed G T) (hd : ∀ a, M (disc a) = disk G a)
    (S : Stage M D P G.vacuum J C l p) (q : Reading (M (disc 1)) G.vacuum J l p)

open Cap.Twist.Smear (index rate inverse_price)

include hs h hd S

theorem selected (hΩ : ‖G.vacuum‖ = 1) (hK : 0 ≤ K) (ht : |t| ≤ K+2)
    (hr : r ∈ Ioc (0:ℝ) 1) (ha : (r*r)⁻¹ ≤ 1+gap K)
    (hB : 0 ≤ B) (hd' : 0 ≤ d) (hN : 16*(1+d) ≤ N)
    {X : ℕ → Row.self (M (disc 1))} {Y : ℕ → Row.self (M (disc 1)).commutant}
    (hp : ∀ n : ℕ, Filtered.Collar.Pair (M := M) q (X n) (Y n) z
      (B*level n^d) (B*level n^(d-(N:ℝ)))) :
    ∃ X' Y', Placed q r t (X (index d K)) (Y (index d K)) X' Y' ∧
      ‖Row.opposite q.disk.1 q.disk.2 Y' -
        inverse J l p r (unitary (standard q.disk.1 q.disk.2) (-t) z)‖ ≤
          2*fee B d * exp (-Cap.Twist.Smear.rate d*K^2) ∧
      ‖Row.quarter q.disk.1 q.disk.2 X' -
        inverse J l p r (unitary (standard q.disk.1 q.disk.2) (-t) z)‖ ≤
          2*fee B d * exp (-Cap.Twist.Smear.rate d*K^2) := by
  have hn : 2*d+2 ≤ N := by linarith only [hN,hd']
  obtain ⟨X',Y',h₁,h₂⟩ := (lift hs h hd S q hΩ hK ht hr ha hB hd' hn hp).2.2 (index d K)
  have hc := h₂.trans (inverse_price hd' hB K)
  exact ⟨X',Y',h₁,hc,by rw [← h₁.equal]; exact hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
