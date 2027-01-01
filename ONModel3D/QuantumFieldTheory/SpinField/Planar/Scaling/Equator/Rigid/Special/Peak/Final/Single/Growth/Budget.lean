module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Growth.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Growth.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Variation.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the common rate of the tested real readings, then that of the translated differences and drift. Both rates precede the choice of physical windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open Mild (rate)
variable {s : Schedule ν B} {J E : ℝ}


structure Budget {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}
    (s : Schedule ν B) (C J K E D L H : ℝ) : Prop where
  unit : 1 ≤ H
  sensor : 8*Wall.pointFee s.P C ≤ H
  pair : Points.pairCost s.P C s.N ≤ H
  left : singleCost s ≤ H
  joint : fee s C J E D ≤ H
  expense : L*(4*(2*(1+K))+1)+4*(2*(1+K)) ≤ H

theorem budget (s : Schedule ν B) (C J K U : ℝ) :
    ∃ R ≥ (1:ℝ), ∀ᶠ x : ℝ in atTop, Budget (tune s U x) C J K
      (exp x) (exp (4*x)) (exp (3*x)) (exp (R*x)) := by
  have hl : Mild (fun t => singleCost (tune s U t)) := by
    unfold singleCost
    dsimp only [tune]
    exact (Mild.full s U).mul (Mild.fixed _)
  have he : Mild (fun t => exp (3*t)*(4*(2*(1+K))+1)+4*(2*(1+K))) :=
    ((Mild.rate 3).mul (Mild.fixed _)).add (Mild.fixed _)
  obtain ⟨R,hR,h⟩ := ((hl.max (Mild.price s C J U)).max he).bound
  have ht := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (zero_lt_one.trans_le hR))
  refine ⟨R,hR,?_⟩
  filter_upwards [h,ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (8*Wall.pointFee s.P C),
    ht.eventually_ge_atTop (Points.pairCost s.P C s.N)] with x hx hu hv hw
  rw [max_le_iff,max_le_iff] at hx
  exact ⟨hu,hv,hw,hx.1.1,hx.1.2,hx.2⟩

structure Allow (B H D E J K : ℝ) : Prop where
  left : H ≤ K
  sensor : (2*H^2)*(4*E^2+1) ≤ K
  far : 6*H^2 ≤ K
  left_change : leftCost B H D * J ≤ K
  joint_change : jointCost B H D * (4*E^2+1) * J ≤ K
  outer : 18*D*H^3+D*B*(4*H^2) ≤ K

theorem allow (B U R : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ᶠ x : ℝ in atTop, Allow B (exp (R*x))
      (U*exp (U*x)) (exp x) (U*exp (U*x)) (K*exp (K*x)) := by
  have h := Mild.rate R
  have e := (((Mild.fixed 4).mul (Mild.basic.pow 2)).add (Mild.fixed 1))
  have d := (Mild.fixed U).mul (Mild.rate U)
  have j := (Mild.fixed U).mul (Mild.rate U)
  have hs := (((Mild.fixed 2).mul (h.pow 2)).mul e)
  have hf := (Mild.fixed 6).mul (h.pow 2)
  have hl : Mild (fun x => leftCost B (exp (R*x)) (U*exp (U*x))) :=
    (((Mild.fixed _).mul h).add ((Mild.fixed _).mul (h.pow 2))).add
      ((d.mul (Mild.fixed _)).mul h)
  have hj : Mild (fun x => jointCost B (exp (R*x)) (U*exp (U*x))) :=
    (((Mild.fixed _).mul (h.pow 2)).add ((Mild.fixed _).mul (h.pow 3))).add
      ((d.mul (Mild.fixed _)).mul ((Mild.fixed _).mul (h.pow 2)))
  have ho := (((Mild.fixed 18).mul d).mul (h.pow 3)).add
    ((d.mul (Mild.fixed B)).mul ((Mild.fixed 4).mul (h.pow 2)))
  obtain ⟨K,hK,hk⟩ := (((h.max hs).max hf).max
    (((hl.mul j).max ((hj.mul e).mul j)).max ho)).bound
  refine ⟨K,hK,hk.mono fun x hx => ?_⟩
  have hv := hx.trans (le_mul_of_one_le_left (exp_pos _).le hK)
  simp only [max_le_iff] at hv
  exact ⟨hv.1.1.1,hv.1.1.2,hv.1.2,hv.2.1.1,hv.2.1.2,hv.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
