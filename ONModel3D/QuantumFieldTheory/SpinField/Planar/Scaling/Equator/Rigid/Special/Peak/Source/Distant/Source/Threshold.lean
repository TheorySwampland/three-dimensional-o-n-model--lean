module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Source.Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The threshold grows as a fixed power of the geometric budget.
After this point even a small power of the current radius absorbs
all fixed constants and the angular length loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

variable {R T N n P Z J E V : ℝ}

def order (δ : ℝ) := 8/δ

theorem order_large (hd : δ ∈ Ioc (0:ℝ) (1/1000)) : 1 ≤ order δ :=
  (one_le_div hd.1).mpr (by linarith only [hd.2])

structure Threshold (Z K D N T : ℝ) (G : Primitive.Control) : Prop where
  one : 1 ≤ Z
  initial : 10^10 ≤ Z
  high : exp 5 ≤ Z
  base : 4 ≤ Z
  regular : expense K 1 ≤ Z
  correction : D^2 ≤ Z
  grid : N ≤ Z
  cutoff : T ≤ Z
  remote : G.cost*10^33 ≤ Z

theorem threshold (K D N T : ℝ) (G : Primitive.Control) :
    ∃ Z, Threshold Z K D N T G := by
  obtain ⟨Z,hZ⟩ := (show Set.Finite
    {(1:ℝ),10^10,exp 5,4,expense K 1,D^2,N,T,G.cost*10^33} by simp).bddAbove
  exact ⟨Z,by constructor <;> apply hZ <;> simp⟩

theorem absorb (hd : 0 < δ) (hz : 1 ≤ Z) (hp : 1 ≤ P)
    (he : Z^(δ⁻¹)*P^(order δ) ≤ k) : Z*P^8 ≤ k^δ := by
  have h₁ := one_pos.trans_le hz
  have h₂ := one_pos.trans_le hp
  have hh := rpow_le_rpow (by positivity) he hd.le
  rw [mul_rpow (by positivity) (by positivity),← rpow_mul h₁.le,← rpow_mul h₂.le,
    inv_mul_cancel₀ hd.ne',rpow_one,order,div_mul_cancel₀ _ hd.ne',
    show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,rpow_natCast] at hh
  exact hh

structure Room (G : Primitive.Control) (K D N T P k δ : ℝ) : Prop where
  small : δ ∈ Ioc (0:ℝ) (1/1000)
  unit : 1 ≤ P
  costs : ∃ Z, Threshold Z K D N T G ∧ Z*P^8 ≤ k^δ
  magnitude : 1 ≤ k

theorem room (ht : Threshold Z K D N T G) (hd : δ ∈ Ioc (0:ℝ) (1/1000))
    (hp : 1 ≤ P) (hk : Z^(δ⁻¹)*P^(order δ) ≤ k) : Room G K D N T P k δ :=
  ⟨hd,hp,⟨Z,ht,absorb hd.1 ht.one hp hk⟩,
    (one_le_mul_of_one_le_of_one_le (one_le_rpow ht.one (inv_pos.mpr hd.1).le)
      (one_le_rpow hp (zero_le_one.trans (order_large hd)))).trans hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
