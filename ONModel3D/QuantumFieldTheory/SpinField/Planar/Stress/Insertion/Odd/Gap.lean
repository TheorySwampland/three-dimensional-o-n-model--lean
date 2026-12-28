module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! The same spin-two identification holds up to a fixed positive
gap chosen before any local sequence. -/


open NonGaussian Fixed Fixed.Construction Scaling
open QFTInfra.Field.CorrelationFunction
open Stress.Visible.Spin

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p q ε : ℝ}
    {G F : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {Z : Gap.Local c n} {x : Space G Δ}


variable {δ : ℝ}

def GapAbove (G : ScalarStressKernel 2 (Fin 2)) (Δ δ : ℝ) : Prop :=
  ∀ p : ℝ, p ≤ 3+δ → Band G Δ p ≤ Band G Δ 3

theorem gap_above (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ 4)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ GapAbove G Δ δ := by
  obtain ⟨δ,hδ,hδ',h⟩ := band_membership_gap hc hb (by norm_num : (3:ℝ) < 4) hf
  exact ⟨δ,hδ,by linarith only [hδ'],h⟩

theorem magnetic_gap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ GapAbove (magneticExtension K) Δ δ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  exact gap_above hc hb (Fixed.Construction.Visible.Volume.finite hν hS h ht _)

theorem GapAbove.identifies (hδ : GapAbove G Δ δ)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ 3))
    (hg : Gain (spin G) Δ q) (hq : 2 < q)
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hz : Z.Presents ν z F 1) (hv : Visible G F Δ p c x) (hp : p ≤ 3 + δ) :
    Identifies hc hb c x := by
  have hs := sector_of_local hv hc hν hn hz
  have hx := hs.primary hc hb hf hg hq (hδ _ hp hv.mem) le_rfl
  exact ⟨hx,hs,hs.tensor hc hb hx⟩

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
