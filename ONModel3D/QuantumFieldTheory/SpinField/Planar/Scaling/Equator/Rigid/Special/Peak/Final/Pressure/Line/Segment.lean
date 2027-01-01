module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Pressure.Marked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! If the signed direction has a unit positive majorant, the whole affine segment has a common bound proportional to the unperturbed partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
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
open Source.Expansion (Segment)
open Single.Pressure (Small Power)

theorem segment (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hr : Single.Pressure.Ratio F B K)
    (hf : PositiveSource f B) (hg : CompactSource g)
    (hh : ∀ t, |t| ≤ 1 → PositiveSource (affine f g t) B)
    (hu : ∃ u, Single.Pressure.Small u ∧ ∀ y, |g y| ≤ u y) :
    Segment F f g B ((1+K)*F.mass f) := by
  obtain ⟨u,h₁,h₂⟩ := hu
  have he := Single.Pressure.simple hν hρ hr hf h₁ (Power.one F B 2)
    1 abs_one (fun _ => 1) continuous_const (fun _ => abs_one.le)
  have hi : F.mass (affine f u 1) ≤ (1+K)*F.mass f := by
    apply le_trans (le_abs_self _)
    simpa only [Source.Expansion.raw,Pi.mul_apply,Pi.one_apply,Function.comp_apply,
      one_mul,Frame.mass] using he
  refine ⟨hν,hρ,hf.toCompactSource,hg,hh,fun t ht => ?_⟩
  refine (Frame.mass_mono hν hρ (hh t ht).toCompactSource
    (Source.Expansion.compact hf.toCompactSource h₁.1.toCompactSource 1)
    (hh t ht).nonneg ?_).trans hi
  intro y
  change f y+t*g y ≤ f y+1*u y
  rw [one_mul]
  refine add_le_add le_rfl ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (h₂ y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
