module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Physical.Panel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Freeze the scale-independent costs and then absorb all rough prices in the interpolation degree. The resulting statement is pointwise in the late visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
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
open Equator.Quiet.Profile.Insertion (Frame Rate Edge rate edge pricing)
open Source.Insertion (drift)
open Source.Representation.Wall (width δ μ)
variable {s : Schedule ν B} {n m k : ℕ} {J R V c : ℝ}


namespace Model

structure Terms (Z : Model ν B L) (K R A : ℝ) : Prop where
  large : 1 ≤ K
  budget : ∀ᶠ x : ℝ in atTop, Budget (tune Z.base K x) Z.C Z.J Z.K
    (exp x) (exp (4*x)) (exp (3*x)) (exp (R*x))
  allow : ∀ᶠ x : ℝ in atTop, Allow B (exp (R*x)) (K*exp (K*x)) (exp x)
    (K*exp (K*x)) (A*exp (A*x))

theorem terms (Z : Model ν B L) (hK : 1 ≤ K) :
    ∃ R ≥ (1:ℝ), ∃ A ≥ (1:ℝ), Z.Terms K R A := by
  obtain ⟨R,hR,hr⟩ := budget Z.base Z.C Z.J Z.K K
  obtain ⟨A,hA,ha⟩ := Single.allow B K R
  exact ⟨R,hR,A,hA,hK,hr,ha⟩

structure Late (Z : Model ν B L) (K R A b c γ M : ℝ) : Prop where
  time : 0 ≤ M
  budget : Budget (tune Z.base K (γ*M)) Z.C Z.J Z.K
    (exp (γ*M)) (exp (4*(γ*M))) (exp (3*(γ*M))) (exp (R*(γ*M)))
  allow : Allow B (exp (R*(γ*M))) (K*exp (K*(γ*M))) (exp (γ*M))
    (K*exp (K*(γ*M))) (A*exp (A*(γ*M)))
  mesh : ∀ F : Frame, M ≤ F.t → F.ρ = (exp (-b*M))^2 →
    Mesh Z F (exp (-b*M)) (exp (-c*M))
  tests : ∃ N, 2*(rough Z.C ((exp (-b*M))^2)+Z.K) ≤ N ∧
    roughRead Z.base Z.K (exp (4*(γ*M))) (exp (-c*M)) (rough Z.C ((exp (-b*M))^2)) ≤ N ∧
    Transfer 1 N (exp (3*(γ*M)))
  shift : |Frame.countUnit Z.base.T Z.base.C (exp (2*(γ*M))) γ 1| * exp (γ*M) ≤ exp (4*(γ*M))

theorem Terms.late {Z : Model ν B L} (h : Z.Terms K R A)
    (hb : b ∈ Ioc (0:ℝ) (1/8)) (hc : 0 < c) (hd : 4*c ≤ b) (hγ : 0 < γ) :
    ∀ᶠ M : ℝ in atTop, Z.Late K R A b c γ M := by
  obtain ⟨N,_,hn⟩ := Mild.series Z.base Z.C Z.K b c γ
  have ht := tendsto_id.const_mul_atTop hγ
  filter_upwards [eventually_ge_atTop (0:ℝ),ht.eventually h.budget,ht.eventually h.allow,
    growth Z hb.1 hc hd hb.2,hn,transfer hγ N,ht.eventually (shift Z.base.T Z.base.C γ)]
    with M hm hh ha hg hi hj hs
  exact ⟨hm,hh,ha,hg,⟨_,hi.1,hi.2,by rw [← mul_assoc]; exact hj 1 (exp_le_one_iff.mpr
    (neg_nonpos.mpr hm))⟩,hs⟩

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
