module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.OpenTest

/-! When no common layer exists, extend the test by multiplying its mean by the closed value. Both size inequalities still hold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (actual)

variable {s : Shape} {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

open QFTInfra.Foundation (Point)
open Eliminate.Wall (channel)
open scoped Ring
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (views project bounded_project)
variable {O : Set (Point 2)} {z : Spacing → Spacing}
    {hν : IsFreeBoundaryState betaChi ν} {D K L T : ℝ} {x : Data s}
    {i : Option (Chain s)} {h : Fits R T A B x}

local notation "budget" => K^endpoints s * expense κ L^marks s
local notation "limitCost" => D^endpoints s * q^marks s

theorem Series.absent (hs : Series hν e F G h K L D q) (hK : 1 ≤ K) (O : Set (Point 2)) :
    ∃ Z : Observable, IsBoundedObservable Z ∧ (∀ σ, |Z σ| ≤ budget) ∧
      (∫ σ, Z σ ∂ν.toMeasure) = Tree.value hν e F G h ∧
      ∀ v : LocalBall T O, |∫ σ, Z σ * v.val σ ∂ν.toMeasure| ≤ limitCost := by
  have h₀ : Place R A B x none ∅ := ⟨fun _ _ _ hu => hu.elim,fun _ _ _ hu => hu.elim⟩
  obtain ⟨Y,hy,hb,he,hh,_⟩ := hs.dual hK h₀
  let a := Tree.value hν e F G h
  have ha : |a| ≤ limitCost := by
    rw [show a = _ from he.symm]
    simpa only [show (blank T ∅).val = fun _ => 1 from rfl,mul_one] using hh (blank T ∅)
  have ht : |a| ≤ budget := by
    rw [show a = _ from he.symm]
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono (hy.integrable ν).abs (integrable_const budget) hb
  refine ⟨fun _ => a,⟨measurable_const,_,fun _ => ht⟩,fun _ => ht,by simp [a],fun v => ?_⟩
  have hv : IsBoundedObservable v.val := ⟨v.property.1,1,v.property.2.1⟩
  have hv' : |∫ σ, v.val σ ∂ν.toMeasure| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono (hv.integrable ν).abs (integrable_const (1:ℝ)) v.property.2.1
  rw [integral_const_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv').trans ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
