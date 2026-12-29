module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Stages
import Mathlib.Tactic.Ring

/-! Iteration at the moving depth. The signed update contracts
fast enough to pay for errors growing by a factor of two per
backward step. The bound on the terminal velocity is independent
of the number of intervening stages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}


open Thermal.Exclusion.Wall.Prediction (Pin)
local notation "Ω" => SpinConfiguration 2

private theorem dyadic {F : ℕ → ℝ} {n : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hi : F 0 ≤ d*2^n)
    (hs : ∀ i < n, F (i+1) ≤ 1/4*F i + d*2^(n-(i+1))) :
    F n ≤ 2*d := by
  have h (i : ℕ) (hi' : i ≤ n) : F i ≤ 2*d*2^(n-i) := by
    induction i with
    | zero =>
      rw [Nat.sub_zero]
      exact hi.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hd one_le_two) (by positivity))
    | succ i ih =>
      refine (hs i hi').trans ?_
      refine (add_le_add
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num : (0:ℝ) ≤ 1/4))
        le_rfl).trans_eq ?_
      rw [show n-i = n-(i+1)+1 by omega,pow_succ]
      ring
  simpa only [Nat.sub_self,pow_zero,mul_one] using h n le_rfl

theorem Joint.iterate (u : Joint hν hS h hψ freq δ τ g m z t (1/4))
    {P : Sensor (A × Tag.Bits) 0 L} {k : ℕ} {H r₀ b : ℝ}
    (hH : 0 < H) (hp : Pin H) (hr₀ : 0 ≤ r₀) (hδ : Real.sqrt H * r₀ ≤ δ/2)
    (hτ : τ ≤ δ/2) (ha : Tag.Aligned L P.read) (hr : Repeated L P.read)
    (hc : ∀ i a, Continuous fun σ => (P.read σ i).mass a)
    (hi : square (Tag.ideal ν ψ f R h.continuous e freq L) P ≤ r₀^2)
    (hs : ∀ i < k, accepted ν g m z t L i)
    (V : ℕ → Ω → A × Tag.Bits → ℝ) (hv : ∀ i ≤ k, Tangent (radius m L i) (V i))
    (hb : 0 ≤ b) (hstart : size L (V 0) ≤ b*2^k)
    (hstep : let K := Mask.update ψ f R e freq g m z t
      ∀ i < k, size (radius m L (i+1))
        (V (i+1) - advance m K (stages P m K i) (V i)) ≤ b*2^(k-(i+1))) :
    size (radius m L k) (V k) ≤ 2*b := by
  let K := Mask.update ψ f R e freq g m z t
  apply dyadic (F := fun i => size (radius m L i) (V i)) hb hstart
  intro i hi'
  have hA := u.admissible hH hp hr₀ hδ hτ ha hr hi
    (k := i) (fun j hj => hs j (hj.trans hi'))
  have hnext := Shrinks.step u.signed (hs i hi') hA (stages_continuous P m K hc i)
    (hv i hi'.le) (hv (i+1) hi').continuous
  exact hnext.trans (add_le_add le_rfl (hstep i hi'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
