module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Evidence
import Mathlib.Tactic.Linarith

/-! The two finite readings yield the full comparison data. Only the common cut is tested on both sides of the collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular Set
open Cap.Local (response)
open UniqueCFT.Geometry.Wedge (Flow Motion Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation anti)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (Stage Heated disk unitRadial disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Smear (cut)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D₀ : VonNeumannAlgebra H} {P : Set H}
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H} {J C : Conjugation H}
    {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {R : H →L[ℂ] H}
    {v : H} {n N m : ℕ} {z : ℂ} {a : ℝ → ℂ} {A B D E L d ε : ℝ}

variable (q : Reading (M (disc 1)) G.vacuum J l p)
    (hs : Space G T V) (hSpeed : Speed G T)
    (hd : ∀ r, M (disc r) = disk G r) (hΩ : ‖G.vacuum‖ = 1)

local notation "S₁" => standard (And.left (Reading.disk q)) (And.right (Reading.disk q))

include hs hSpeed hd hΩ in
theorem evidence {X : Row.self (M (disc 1))} {Y : Row.self (M (disc 1)).commutant}
    {b e : ℝ} (hc : Filtered.Collar.Pair (M := M) q X Y v b e)
    (hA : 1 ≤ A) (hL : 0 ≤ L) (hk : 4 ≤ L^2) (hm : 2*(m:ℝ) ≤ L^2)
    (hw : Interval M G.vacuum S₁ a X Y L (exp (D*L+E)) m ε)
    (hp : Both M G.vacuum (cut S₁ n z L v) L A)
    (hz : ⟪G.vacuum,cut S₁ n z L v⟫_ℂ = 0)
    (hX : ‖X‖ ≤ exp (L^2/4)) (hY : ‖Y‖ ≤ exp (L^2/4))
    (h₁ : ‖cut S₁ n z L v - cut S₁ n (z+Smear.height) L (X.val G.vacuum)‖ ≤ exp (-(L^2)/8))
    (h₂ : ‖cut S₁ n z L v - cut S₁ n (z-Smear.height) L (Y.val G.vacuum)‖ ≤ exp (-(L^2)/8)) :
    ∃ x y : H, Smear.Evidence S₁ v n z L D (E+constant A m) (2*m)
      (remainder A D E m L ε) a a x y (X.val G.vacuum) (Y.val G.vacuum) := by
  obtain ⟨B₁,B₂,F₁,F₂,hi,ho,u₁,v₁,u₂,v₂,hF,hG,ha,hx,hy⟩ := hw
  have u₁' : Cyclic B₁.commutant.commutant G.vacuum := by
    rwa [VonNeumannAlgebra.commutant_commutant]
  obtain ⟨pi,po⟩ := prepared hp hi ho
  obtain ⟨x,_,hn,hx',he⟩ := scale v₁ u₁' hΩ hF (exp_pos _).le hA hL hk hm le_rfl hz pi
  obtain ⟨y,_,hn',hy',he'⟩ := scale u₂ v₂ hΩ hG (exp_pos _).le hA hL hk hm le_rfl hz po
  have hu (t : ℝ) (ht : t ∈ Icc (-L) L) : |-t| ≤ L+2 := by
    rw [abs_neg]
    exact (abs_le.mpr ht).trans (le_add_of_nonneg_right zero_le_two)
  refine ⟨x,y,hn,hn',?_,h₁,h₂,?_,?_⟩
  · refine (paired he he' (ha _ (tangent hA hp hi ho))).trans ?_
    rw [remainder,two_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · intro t ht
    have hi' := hi (Boost.collar_test hs hSpeed hd q.disk.1 q.disk.2 hL (hu t ht)
      hc.inside hc.outside).1
    exact (evaluate (M := B₁.commutant) (T := X) (unitary_vacuum q.disk.1 q.disk.2 (-t))
      (by rwa [VonNeumannAlgebra.commutant_commutant]) hX hx' (hx t ht)).trans
        (remainder_le A D E m L ε)
  intro t ht
  have ho' := anti ho (Boost.collar_test hs hSpeed hd q.disk.1 q.disk.2 hL (hu t ht)
    hc.inside hc.outside).2
  exact (evaluate (T := Y) (unitary_vacuum q.disk.1 q.disk.2 (-t)) ho' hY hy'
    (hy t ht)).trans (remainder_le A D E m L ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
