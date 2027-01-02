module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Collar.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Reality
import Mathlib.Tactic.Linarith

/-! For a radial eigenstate the cost of simultaneous preparation on the two sides is exponential in accuracy and independent of the modular time horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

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

include S h q hs hSpeed hd hΩ

theorem prepare_real (hd' : 0 < d) (hz : J.act z = z)
    (he : unitRadial J l p z = exp (-d) • z) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ K : ℝ, 0 ≤ K → ∀ t : ℝ, |t| ≤ K+1 →
      Both M G.vacuum (U t z) K A := by
  obtain ⟨n,hn⟩ := exists_nat_gt (d+1)
  obtain ⟨C,hC,hb⟩ := Filtered.collar S h q hd' hz he n
  obtain ⟨A,hA,hw⟩ := Prepare.weight hC hd' hn.le
  refine ⟨A,hA,fun K hK t ht => ?_⟩
  have hp (k : ℝ) (hk : 1 ≤ k) :
      Admits (M (disc (1-Boost.Collar.gap K))) G.vacuum (U t z) (exp (A*k)) (exp (-k)) ∧
      Admits (M (disc (1+Boost.Collar.gap K))).commutant G.vacuum (U t z) (exp (A*k)) (exp (-k)) := by
    obtain ⟨T,hT,r,hr,hn,he⟩ := hw k hk
    obtain ⟨X,Y,g⟩ := hb T hT
    obtain ⟨h₁,h₂⟩ := Prepare.test q hs hSpeed hd hΩ g hK ht hr
    exact ⟨h₁.bound hn he,h₂.bound hn he⟩
  exact ⟨fun k hk => (hp k hk).1,fun k hk => (hp k hk).2⟩

theorem prepare (hd' : 0 < d) (he : unitRadial J l p z = exp (-d) • z) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ K : ℝ, 0 ≤ K → ∀ t : ℝ, |t| ≤ K+1 →
      Both M G.vacuum (U t z) K A := by
  obtain ⟨A,hA,ha⟩ := prepare_real S h q hs hSpeed hd hΩ hd' (Filtered.fixed J z)
    (Filtered.real_mode S.heats he)
  obtain ⟨B,_,hb⟩ := prepare_real S h q hs hSpeed hd hΩ hd' (Filtered.fixed J (-Complex.I • z))
    (Filtered.imag_mode S.heats he)
  refine ⟨2*max A B+1,by linarith only [hA,le_max_left A B],fun K hK t ht => ?_⟩
  rw [Filtered.parts J z,map_add,map_smul]
  exact (ha K hK t ht).combine (hb K hK t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
