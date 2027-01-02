module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Vacuum.Result
import Mathlib.Tactic.NormNum

/-! Each nonterminal or terminal angular clipping charge has a
physical full-sector representative on the same normalized disk.
The coefficient bound is uniform after the displayed logarithmic loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Vacuum

open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (scaling disk disk_dilate)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Entropy.Pulse (planeNet)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {u w σ d l : ℝ} {k N n j : ℕ}

open Thermal.Dose.Transport.Physical
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow)
open Twist.Fan (radius)
open Set

variable [TopologicalSpace.SeparableSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {L : VonNeumannAlgebra H} {P : Set H}
    {J C : Conjugation H} {r : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {m : H →L[ℂ] H} {c : ℝ}

local notation "D" => planeNet G.net

variable (S : Space G T V) (h : Speed G T) (K : Kinematics G)
    (g : Stage M L P G.vacuum J C r p)
    (a : Heated M L P C (unitRadial J r p) m)
    (q : Reading (M (disc 1)) G.vacuum J r p)

include S K g a in
theorem physical (hc : Corner.Circles G) (hm : Seamless D) (hΩ : ‖G.vacuum‖ = 1)
    (hu : M (disc 1) = disk G 1) (hd : 0 < d) (hdil : Cell.Dilates G)
    (hv : Read.Dyadic.Detects D G.vacuum) (hr : Rim.Small G) (hs : c ∈ Ioc (0:ℝ) (1/16)) :
    ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧
      ∀ {k N n j : ℕ} {u t σ : ℝ}, Fan.width k 0 ≤ ε →
      Mesh.Setting D k N (radius u 1) (radius u 2) u t c → |σ| = 1 → n ≤ N → j < count k n →
      Twist.Price.Bounded q (Sheet.normalize h V σ u k n j)
        (Mesh.charge D G.vacuum k (radius u 1) (radius u 2) t n j) d
        (R * Log.loss u 30 * (Fan.relative N n)^((1:ℝ)/32)) := by
  obtain ⟨ε,A,B,hε,hA,hB,hh⟩ := costs hm hΩ hdil hv hr hs
  obtain ⟨R,hR,hp⟩ := Mesh.price S h K g a q hc hm hΩ hu hd
    (by norm_num : 0 < (1:ℝ)/32) zero_le_two hA.le hB.le 30
  exact ⟨ε,R,hε,hR,fun hw h hσ hn hj => hp h hσ hn hj (hh hw h hn hj)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Vacuum
end
