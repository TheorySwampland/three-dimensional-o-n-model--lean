module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Spending
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Absorb the pressure and test prices into the common error for both endpoint observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Price (Paid)
open Source.Representation
open Source.Expansion (Schedule actual corrected)
open Source.Cloud (Slice)
variable {C B δ γ : ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open Source.Insertion (point_bounded)
open Source.Expansion (counter counter_le)
variable {S : Scheme F.ν}

variable {m n p p' y₁ y₂ e j D₀ N Z A : ℝ}

theorem Size.small (hm : 100 ≤ m) (hx : |a| ≤ 32) : Size m a :=
  hx.trans ((by linarith only [hm] : (32:ℝ) ≤ m+1).trans (add_one_le_exp _))

theorem estimates (hm : 100 ≤ m) (hn : 1024*m ≤ n) (hN : 1024*n ≤ N)
    (ha : Size m A) (hh : Size m H) (hk : Size m K) (hc : Size m C) :
    let B := exp (20*m)
    let E := exp (-(100*m))
    let R := exp (5*n)
    let L := R+R*R
    let r := exp (-(N/2))
    pGap K L C r E ≤ exp (-(40*m)) ∧ A*sensorGap H K L R C r E B ≤ exp (-(40*m)) := by
  intro B E R L r
  have hb : Size (20*m) B := Size.exact_exp _
  have he : Size (-(100*m)) E := Size.exact_exp _
  have hr : Size (5*n) R := Size.exact_exp _
  have hl : Size (11*n) L := hr.add (hr.mul hr)
    (by linarith only [hn,hm]) (by linarith only [hn,hm])
  have hj : Size (-(N/2)) r := Size.exact_exp _
  have hd : Size (-(74*m)) (error H E B) := by
    have hv := he.add hb (e := 21*m) (by linarith only [hm]) (by linarith only [hm])
    exact ((hh.mul he).mul hb).add ((hh.mul hv).mul he)
      (by linarith only [hm]) (by linarith only [hm])
  have h₁ := ((Size.small hm (by norm_num : |(8:ℝ)| ≤ 32)).mul hc).add Size.one
    (e := 3*m) (by linarith only [hm]) (by linarith only [hm])
  have h₂ := ((Size.small hm (by norm_num : |(16:ℝ)| ≤ 32)).mul hc).add Size.one
    (e := 3*m) (by linarith only [hm]) (by linarith only [hm])
  have ht := Size.small hm (by norm_num : |(2:ℝ)| ≤ 32)
  constructor
  · have hv := he.add (((hk.mul hl).mul h₁).mul hj)
      (e := -(75*m)) (by linarith only [hm]) (by linarith only [hm,hn,hN])
    exact (hv.add he (e := -(40*m)) (by linarith only [hm]) (by linarith only [hm])).le
  have hv := hd.add (((ht.mul ((hk.mul hl).mul (hk.mul hr))).mul h₂).mul hj)
    (e := -(70*m)) (by linarith only [hm]) (by linarith only [hm,hn,hN])
  have hw := hv.add hd (e := -(60*m)) (by linarith only [hm]) (by linarith only [hm])
  exact ((ha.mul hw).grow (by linarith only [hm] : _ ≤ -(40*m))).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
