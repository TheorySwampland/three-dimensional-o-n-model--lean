module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Test.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single expression contains the shortened scalar and its local subtraction. If the point meets the guard, the coefficient of the unsupported product vanishes. -/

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
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
open Source.Representation.Wall (width δ μ span)
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}
open Pressure (Small Power)
open Source.Expansion (affine_blank)
variable {θ : ℝ}

theorem marked_eq (hρ : 0 < F.ρ) (ha : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g) (hx : IsBoundedObservable X)
    (ht : 0 < F.mass (affine f g t)) (ω : Point 2 → ℝ) (u θ : ℝ) :
    marked F u f g ω θ X t =
      read F u (affine f g t) ω θ X * (F.mass (affine f g t)/F.mass f) := by
  have hh := Expansion.compact hf hg t
  rw [marked,read_eq hρ ha hh hx,bare,test,bulk_eq]
  change _ = ((1-θ)*(Expansion.raw F (affine f g t) _ / F.mass (affine f g t)) -
    F.correction u 0 ω * (f 0+t*g 0) * (Expansion.raw F (affine f g t) _ /
      F.mass (affine f g t))) * _
  rw [Expansion.remove_left hρ hh,div_eq_mul_inv _ (F.mass f),div_eq_mul_inv _ (F.mass f),
    div_eq_mul_inv _ (F.mass f)]
  field_simp

theorem test_eq (ht : 0 < F.mass (affine f g t)) (X : Observable) :
    test F f g X t =
      F.mean (affine f g t) X * (F.mass (affine f g t)/F.mass f) := by
  change _ = Expansion.raw F (affine f g t) X / F.mass (affine f g t) * _
  rw [← mul_div_assoc,div_mul_cancel₀ _ ht.ne']
  rfl

def markedCost (P : Pricing ν B) (K a D L M : ℝ) :=
  2*P.A*(L*a)*(M+K) + D*a*((B+1)*(2*(M+K)))

theorem marked_series (hρ : 0 < F.ρ) (hr : Pressure.Ratio F B K) (hf : PositiveSource f B)
    (hg : Small g) (hx : Power F B I X 2 M)
    {Ω : Finset Site} (hy : Power F B Ω (F.point 0*X) 2 M) {b : Hole} (hb : Guard F u a L b)
    (hu : 0 < u) (hM : 0 ≤ M) (hk : 0 ≤ K)
    (hθ : θ ∈ Icc (0:ℝ) 1) (hd : θ ≠ 1 → Disjoint I b.guard)
    (hc : |F.correction u 0 ω| ≤ D*a) :
    Series (markedCost P K a D L M) (marked F u f g ω θ X) := by
  have hp := P.wall.pos
  have hl := b.charge_nonneg.trans hb.price
  have hA : Series (2*P.A*(L*a)*(M+K)) (fun t => (1-θ)*bare F u f g X t) := by
    by_cases he : θ = 1
    · subst θ
      refine ⟨fun _ => 0,fun i => by rw [abs_zero]; positivity,fun t _ => ?_⟩
      simp
    have hi := bare_series (P := P) hρ hr hf hg hx hb hu (hd he) hM hk
    exact (hi.scale _).mono (mul_le_of_le_one_left hi.nonneg (by
      rw [abs_of_nonneg (sub_nonneg.mpr hθ.2)]
      exact sub_le_self _ hθ.1))
  have hz := (test_series P.free hρ hr hf hg hy).affine (f 0) (g 0)
  refine hA.sub ((hz.scale _).mono ?_)
  rw [abs_of_nonneg (hf.range 0).1,abs_of_nonneg (hg.1.range 0).1]
  exact mul_le_mul hc (mul_le_mul_of_nonneg_right (add_le_add (hf.range 0).2
    (hg.1.range 0).2) (by positivity)) (by have := (hf.range 0).1; have := (hg.1.range 0).1; positivity)
    ((abs_nonneg _).trans hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
