module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Exchange

/-! A single dyadic physical sample, tested on both sides at negative modular time, gives every imaginary period needed by the logarithmic window argument. -/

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
open Smear (cut height index)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D₀ : VonNeumannAlgebra H} {P : Set H}
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H} {J C : Conjugation H}
    {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {R : H →L[ℂ] H}
    {v : H} {n N m : ℕ} {z : ℂ} {a : ℝ → ℂ} {A B D E L d ε : ℝ}

variable (S : Stage M D₀ P G.vacuum J C l p)
    (h : Heated M D₀ P C (unitRadial J l p) R)
    (q : Reading (M (disc 1)) G.vacuum J l p)
    (hs : Space G T V) (hSpeed : Speed G T)
    (hd : ∀ r, M (disc r) = disk G r) (hΩ : ‖G.vacuum‖ = 1)

local notation "S₁" => standard (And.left (Reading.disk q)) (And.right (Reading.disk q))

include S h hs hSpeed hd hΩ

theorem periodic (hd' : 0 < d) (he : unitRadial J l p v = exp (-d) • v)
    (hB : 0 ≤ B) (hN : 16*(1+d) ≤ N)
    {X : ℕ → Row.self (M (disc 1))} {Y : ℕ → Row.self (M (disc 1)).commutant}
    (hp : ∀ j, Filtered.Collar.Pair (M := M) q (X j) (Y j) v
      (B*Cone.level j^d) (B*Cone.level j^(d-(N:ℝ))))
    (ha : Moderate a)
    (hw : ∃ (D E : ℝ) (m : ℕ) (ε : ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ L : ℝ in atTop, Interval M G.vacuum S₁ a (X (index d L)) (Y (index d L))
        L (exp (D*L+E)) m (ε L)) :
    ∀ n : ℕ, 0 < n → Function.Periodic (test a n) ((2:ℂ)*π*Complex.I) := by
  obtain ⟨D,E,m,ε,hε,hh⟩ := hw
  intro n hn
  apply Smear.periodic (S := S₁) (v := v) hn ha
  intro z
  obtain ⟨A,hA,ht⟩ := Smear.prepared S h q hs hSpeed hd hΩ hd' he n z
  refine ⟨D,E+constant A m,2*m,_,remainder_tends hε A D E m,?_⟩
  filter_upwards [hh,large m,Smear.sampled q hΩ hd'.le hB hN hp hn z] with L hw hL hs'
  obtain ⟨hl,hk,hm⟩ := hL
  obtain ⟨hx,hy,h₁,h₂⟩ := hs'
  obtain ⟨x,y,hr⟩ := evidence q hs hSpeed hd hΩ (hp (index d L)) hA hl hk hm hw
    (ht L hl) (Smear.orthogonal S h q hd' he n z L) hx hy h₁ h₂
  exact ⟨x,y,_,_,hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
