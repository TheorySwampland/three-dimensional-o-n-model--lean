module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Pair

/-! The scale comparison for the charged characteristic functions
uses only the near disk paired against the same orbit. Neither
large-distance measurements nor annular limit laws enter the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical Critical.Interaction Uniqueness QFTInfra.Foundation
open scoped Topology
open Wall.Separation
open Selection.Threshold (Fiber)
open Delete.Exterior (Motion PointField limits)
open Mixing (averaged)

variable {ι : Type} {l : Filter ι} {j : ι → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {d Δ t : ℝ} (h : Realizes ν S p u Q)

theorem part_value (hS : IsRawField S) (f : ℝ × ℕ × ι → Wall.Pair) (g : Annulus t)
    (z : ℝ × ℕ × ι) (e : Bool) :
    part e (Dose.Uniform.phase h (fun z => j z.2.2) (fun z => averaged (f z)) g.val z) =
      2 * value (component h j e g) f z.1 z.2 -
      ∫ _ : SpinConfiguration 2, (1:ℝ) ∂(fieldMeasure (averaged (f z))).toMeasure :=
  by rw [integral_part h hS]; simp only [value,component]

variable {P : Fiber} [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {v : P.E}
  {K : Family (u ∘ j) Axial.width} {C : ℝ → Frame P l}
  {χ ψ : P.Charge} {R : Requirement P l (u ∘ j)}

def Samples (A : Frame P l) (G : Motion P) (v : P.E)
    (K : Family (u ∘ j) Axial.width) (d Δ : ℝ) : Prop :=
  ∀ (r : Spacing) (g : Annulus 1) (e : Bool), Matched A G v K d 3 r.val
    (component h j e g) (component h j e (Annulus.outward r Δ g))

theorem stable (hS : IsRawField S) (hj : Tendsto j l atTop)
    (Y : Signed.Realization C χ ψ R)
    (hk : PointField A (G.orbit (P.bottom χ) (P.ground χ)) (P.bottom χ) Y.K)
    (hu : Distance.Uniform l atTop (u ∘ j) (fun z => averaged (Y.Q z)))
    (hs : Samples h A G (P.ground χ) Y.K (P.bottom χ) Δ) :
    Dose.Uniform.Stable h (fun z => j z.2.2) (fun z => averaged (Y.Q z))
      (limits l atTop) Δ := by
  intro r g
  refine complex_zero fun e => ?_
  have hn := h.strict.tendsto_atTop.comp hj
  have hf := component_test h hj one_pos e g
  rw [one_mul] at hf
  have hw := component_test h hj r.property e (Annulus.outward r Δ g)
  have he := ((hs r g e).equal r.property (by norm_num) hk hn hf hw Y.inner Y.outer hu).const_mul 2
  rw [mul_zero] at he
  refine he.congr fun z => ?_
  rw [map_sub,part_value h hS,part_value h hS]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase
end
