module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Many
public import UniqueCFT.Lattice.Report.Local

/-! The activated letters are prescribed. Average all other letters
in their original kernel, then pair the signed representatives with
this bounded conditional average. This incurs no cost in the number
of inactive letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Diagram
open UniqueCFT.Report (Law splice)

variable {Ω ι I Z : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype Z]
    {μ : Measure Ω} {P : Layout Volume.Space Ω} {A B L C K ρ ε η : ℝ}
    {S : Finset ι} {w : ι → Flow.Family} {D : ι → ℝ}
    {X : ∀ i, Branch (Flow.form (Flow.kinds (w i))) → Ω → ℝ}

def absolute {s : Shape} (Y : Branch s → Ω → ℝ) (j : Branch s) (ω : Ω) := |Y j ω|

def entry (μ : Measure Ω) (A B : ℝ) (S : Finset ι) (w : ι → Flow.Family)
    (X : ∀ i, Branch (Flow.form (Flow.kinds (w i))) → Ω → ℝ)
    (Q : Ω → I → Law Z) (J : Finset I) (z : I → Z) (g : (I → Z) → ℝ) :=
  ∫ ω, (Law.array (Q ω)).mean (fun v => g (splice J z v)) *
    (∏ i ∈ S, reading A B (picture (w i)) (X i) none) ω ∂μ

theorem entry_le (h : Control A B L C K ρ ε) (hη : 0 ≤ η)
    (hl : Second μ P.leg) (hg : Second μ P.gap)
    (hr : ∀ i ∈ S, Registered A B L (D i) (w i))
    (hd : (S : Set ι).PairwiseDisjoint (fun i => region A B L (picture (w i)) none))
    (ht : ∀ i ∈ S, Tree P μ A B L C K ρ ε (picture (w i)) (absolute (X i)))
    (hi : Integrable (∏ i ∈ S, reading A B (picture (w i)) (absolute (X i)) none) μ)
    (Q : Ω → I → Law Z) (J : Finset I) (z : I → Z) {g : (I → Z) → ℝ}
    (hf : ∀ v, |g v| ≤ 1) :
    |entry μ A B S w X Q J z g| ≤ ∏ i ∈ S, scaleWeight C ρ η ε (D i) (w i) := by
  unfold entry
  refine test_many (X := fun i => absolute (X i))
    (Y := fun ω => (Law.array (Q ω)).mean (fun v => g (splice J z v)) *
      (∏ i ∈ S, reading A B (picture (w i)) (X i) none) ω)
    h hη hl hg hr hd ht hi (.of_forall fun ω => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((Law.array (Q ω)).abs_mean_bound
    (fun v => hf (splice J z v)))).trans_eq ?_
  simp only [reading,Finset.prod_apply,Finset.abs_prod,absolute]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
