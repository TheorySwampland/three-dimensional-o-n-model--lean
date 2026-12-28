module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Both signs of the connected estimate pass through the actual
joint limit. In particular there is no scale-invariance assumption
on the heated law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

open Critical Heat Filter NonGaussian StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation (Config Point)
open Reheat.Reconstruction.Join (insert inserted residue)
open NonGaussian.Bridge.Arm (readCharge)
open Reheat (kernel)
open Stress (position)
open scoped Topology

variable {n : ℕ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {T : ℕ → ℝ} {t : ℝ} {P Q : FieldLaw 2}
    {X : Config 2 n} {y z : Point 2}

def connected (P : FieldLaw 2) (l : Fin n → Bool) (X : Config 2 n) (y z : Point 2) : ℝ :=
  Sign.product P l (insert X y z) - kernel P (y-z) * Sign.cosine P l X

theorem connected_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (l : Fin n → Bool) (hi : Function.Injective X)
    (hy : ∀ i, y ≠ X i) (hz : ∀ i, z ≠ X i) (hp' : y ≠ z) :
    0 ≤ connected P l X y z ∧ connected P l X y z ≤
      (residueLimit P l X y z + residueLimit P l X z y) / 2 := by
  let a (i) := reciprocal (u i) (h.pos i)
  let Y := insert X y z
  let x (i) := Collision.cell (a i) ∘ Y
  let w (i) := (probeUnit ν S p (a i)).val
  let β (i) := temperature betaChi T (u i) t
  have ha : Vanishing a := vanishing_reciprocal h.strict h.pos
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  have hx : Tendsto (fun i => position (a i) ∘ x i) atTop (𝓝 Y) :=
    tendsto_pi_nhds.mpr fun j =>
      (Collision.tendsto_rounded _).comp (Ratio.tendsto_atBot_of_vanishing ha)
  have hY : Function.Injective Y := inserted hi hy hz hp'
  have hu := Sign.product_moving hν hS hp ha hb h.heated l hY hx
  have hd := Sign.denominator_moving hν hS hp ha hb h.heated hY hx
  have h₁ := Sign.grid hν hS hp ha hb h.heated l hi
  have hr := ((residue_limit hν hS hp h hT ht l hi hy hz).add
    (residue_limit hν hS hp h hT ht l hi hz hy)).div_const 2
  let r (i) (v w : Point 2) :=
    residue (β i) l (Collision.cell (a i) ∘ X) (Collision.cell (a i) v) (Collision.cell (a i) w)
  let f (i) := readCharge (XY.freeState (β i))
  let d (i) := Kernel.word (x i 0,x i 1)
  let c (i) := Sign.charge l (Collision.cell (a i) ∘ X)
  let A (i) := w i ^ (n+2) * Angle.pair (f i) (d i) (c i) -
    (w i ^ 2 * f i (d i)) * (w i ^ n * f i (c i))
  have htail (i) : Sign.tail (x i) = Collision.cell (a i) ∘ X := by
    funext j
    simp only [Sign.tail,x,Y,Reheat.Reconstruction.Join.insert,Function.comp_apply,Fin.cons_succ]
  have hlim : Tendsto A atTop (𝓝 (connected P l X y z)) := by
    refine (hu.sub (hd.mul h₁)).congr fun i => ?_
    rw [htail]

  have hrow : ∀ᶠ i in atTop, 0 ≤ A i ∧
      A i ≤ (w i^(n+2)*r i y z + w i^(n+2)*r i z y) / 2 := by
    filter_upwards [hb] with i hβ
    have hm : 0 ≤ Angle.pair (f i) (d i) (c i) - f i (d i) * f i (c i) ∧
        Angle.pair (f i) (d i) (c i) - f i (d i) * f i (c i) ≤ (r i y z + r i z y)/2 :=
      lattice hβ.1.le l (Collision.cell (a i) ∘ X) (Collision.cell (a i) y) (Collision.cell (a i) z)
    have hw := pow_nonneg (probeUnit ν S p (a i)).property.le (n+2)
    change 0 ≤ w i ^ (n+2) at hw
    rw [show A i = w i ^ (n+2) * (Angle.pair (f i) (d i) (c i) -
      f i (d i) * f i (c i)) by unfold A; rw [pow_add]; ring]
    refine ⟨mul_nonneg hw hm.1,(mul_le_mul_of_nonneg_left hm.2 hw).trans_eq ?_⟩
    ring
  exact ⟨ge_of_tendsto hlim (hrow.mono fun _ h' => h'.1),
    le_of_tendsto_of_tendsto hlim hr (hrow.mono fun _ h' => h'.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
