module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Entrance
import Mathlib.Tactic.Ring

/-! Compare a permitted running history with any nearby entrance
sensor. After the entrance the alphabet and channel are unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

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
open Reference
variable [MeasurableSingletonClass A] {H r₀ : ℝ} {a k : ℕ}

theorem compare (u : Rule hν hS h hψ freq δ τ g m z t)
    (hH : 0 < H) (hp : Pin H) (hr : 0 ≤ r₀)
    (hδ : Real.sqrt H*r₀ ≤ δ/2) (hτ : τ ≤ δ/2)
    {P : ℕ → Prop} (hP : ∀ n, P n → accepted ν g m z t L n)
    (hs : ∀ i, a ≤ i → i < a+k → P i)
    {Q : Recovery.Letter.Sensor (A × Tag.Bits) 0 (radius m L a)}
    (ha : Tag.Aligned (radius m L a) Q.read) (hq : Repeated (radius m L a) Q.read)
    (hi : square (masked hν hS h hψ P freq g m z t L a) Q ≤ r₀^2)
    {Y : Letters (A × Tag.Bits)}
    (hy : ∀ N (v : Word (A × Tag.Bits) N), Q.mass ν v = entries Y (box N) v)
    (N : ℕ) (v : Word (A × Tag.Bits) N) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    |(masked hν hS h hψ P freq g m z t L (a+k)).mass ν v -
      entries (K.push^[k] Y) (box N) v| ≤
        (box N).card * Real.sqrt H * (r₀*(1/2)^k) := by
  intro K
  induction k generalizing a r₀ Y with
  | zero =>
    rw [Nat.add_zero,Function.iterate_zero_apply,pow_zero,mul_one,← hy]
    exact mass_distance hν hH hp (masked_repeated hν hS h hψ P freq g m z t L a) hq hr hi v
  | succ k ih =>
    have hn := hs a le_rfl (by omega)
    have hm := (u.calibrated L P hP a).2.mono
      ((min_le_right _ _).trans ((min_le_left _ _).trans hτ))
    have hu := admissible hν hH hp hr hδ hm ha hq hi
    have hc := u.contracts (hP a hn) (u.admissible hP a) hu
    let B := Mask.update ψ f R e freq g m z t
    let Q' := (one Q m B).output
    have hsq : square (masked hν hS h hψ P freq g m z t L (a+1)) Q' ≤ (r₀/2)^2 := by
      simp only [masked,report,hn,↓reduceIte,Tagged.Omit.rule]
      refine hc.trans ((div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
      ring
    have hy' (M : ℕ) (w : Word (A × Tag.Bits) M) :
        Q'.mass ν w = entries (K.push Y) (box M) w := by
      rw [Meet.Restart.push Tagged.Omit.interior,Tagged.Omit.rule]
      unfold Q'
      rw [Meet.Restart.one_mass]
      exact Finset.sum_congr rfl fun x _ => congrArg (· * _) (hy _ x)
    have hδ' : Real.sqrt H*(r₀/2) ≤ δ/2 :=
      (mul_le_mul_of_nonneg_left (half_le_self hr) (Real.sqrt_nonneg _)).trans hδ
    rw [Function.iterate_succ_apply,show a+(k+1) = a+1+k by omega,
      show r₀*(1/2)^(k+1) = r₀/2*(1/2)^k by rw [pow_succ]; ring]
    exact ih (a := a+1) (Q := Q') (Y := K.push Y) (div_nonneg hr zero_le_two) hδ'
      (fun i hi hi' => hs i (by omega) (by omega))
      (Mask.updated ψ f R e freq g m z t (P := Q) ha 0)
      (hq.iterate (K := B) (fun _ => rfl) 0) hsq hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
