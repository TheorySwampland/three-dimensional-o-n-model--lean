module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Result
import Mathlib.Tactic.Linarith

/-! The same pair of filtered tests prepares the evolved vector from either side. Each short orbit fits inside the spare unit of modular time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare

open Real (exp)
open Set
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B N : VonNeumannAlgebra H} {Ω x y z : H} {X Y : H →L[ℂ] H}
    {A C R R' ε ε' k K t : ℝ}

open Thermal.Dose.Transport.Physical (disc)
variable {M : Set ℂ → VonNeumannAlgebra H}

open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (Stage Heated disk unitRadial)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Geometry.Wedge (Motion Flow Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular (standard unitary)

variable {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {D : VonNeumannAlgebra H} {P : Set H} {J C₀ : Conjugation H}
    {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {m : H →L[ℂ] H} {d : ℝ}
    (S : Stage M D P G.vacuum J C₀ l p)
    (h : Heated M D P C₀ (unitRadial J l p) m)
    (q : Reading (M (disc 1)) G.vacuum J l p)
    (hs : Space G T V) (hSpeed : Speed G T)
    (hd : ∀ r, M (disc r) = disk G r) (hΩ : ‖G.vacuum‖ = 1)

local notation "U" => unitary (standard (And.left (Reading.disk q)) (And.right (Reading.disk q)))

theorem evolved {b : ℝ} (W : Motion H)
    (h : Admits B Ω (W x) (exp (Interior.rate*k)*b) (b*exp (-k)))
    (hb : b ≤ R) (hx : ‖x-z‖ ≤ ε) :
    Admits B Ω (W z) (exp (Interior.rate*k)*R) (ε+R*exp (-k)) := by
  have he : ‖W z-W x‖ ≤ ε := by rw [← map_sub,W.norm_map,norm_sub_rev]; exact hx
  exact (h.shift he).bound (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
    (add_le_add_right (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) _)

include hs hSpeed hd hΩ in
theorem test {X : Row.self (M (disc 1))} {Y : Row.self (M (disc 1)).commutant}
    (g : Filtered.Collar.Pair (M := M) q X Y z R ε) (hK : 0 ≤ K)
    (ht : |t| ≤ K+1) (hk : 1 ≤ k) :
    Admits (M (disc (1-Boost.Collar.gap K))) G.vacuum (U t z) (exp (Interior.rate*k)*R) (ε+R*exp (-k)) ∧
    Admits (M (disc (1+Boost.Collar.gap K))).commutant G.vacuum (U t z) (exp (Interior.rate*k)*R)
      (ε+R*exp (-k)) := by
  have hf (r : ℝ) (hr : |r| ≤ 1) : |t+r| ≤ K+2 := by
    linarith only [abs_add_le t r,ht,hr]
  have hh (r : ℝ) (hr : |r| ≤ 1) :=
    Boost.collar_test hs hSpeed hd q.disk.1 q.disk.2 hK (hf r hr) g.inside g.outside
  exact ⟨evolved (U t) (quarter q.disk.1 q.disk.2 hΩ X hk (fun r hr => (hh r hr).1))
    g.boundX g.errorX,
    evolved (U t) (opposite q.disk.1 q.disk.2 hΩ Y hk (fun r hr => (hh r hr).2))
      g.boundY g.errorY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare
end
