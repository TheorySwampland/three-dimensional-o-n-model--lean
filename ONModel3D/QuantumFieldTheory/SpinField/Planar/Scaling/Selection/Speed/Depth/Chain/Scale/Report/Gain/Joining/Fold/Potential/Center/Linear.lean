module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Mean

/-! Moving centering is linear in the input series and removes arbitrary orderwise constant shifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


namespace Center

open Chain.Scale.Report.Gain.Carrier (canon canon_sum layer_size)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand)
open Chain.Scale.Report.Gain.Carrier.Feedback (expand_one)
open Actual.Reverse (Test Row lift Cost normAt)
open Actual.Jet (Graded canonical)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s n k a : ℕ} {d D B : ℝ} {q : Letters A}
    (hp : ∀ S x, 0 < entries q S x)

set_option maxHeartbeats 700000


variable (F : ℕ → Row A s)

theorem mean_sub (V W : ℕ → Hilbert q) (n : ℕ) :
    mean hp F (V-W) n = mean hp F V n - mean hp F W n := by
  simp only [mean,Pi.sub_apply,map_sub,sum_sub_distrib]
  abel

theorem adjust_sub (V W : ℕ → Hilbert q) (n : ℕ) :
    adjust hp F (V-W) n = adjust hp F V n - adjust hp F W n := by
  rw [adjust,adjust,adjust,mean_sub,Pi.sub_apply,sub_smul]
  abel

theorem independent (h : ∀ j < n, F j 1 = 0)
    {V W : ℕ → Hilbert q} (e : ∀ j ≤ n, ∃ c : ℝ, W j = V j - c • (Hilbert.tests q).one) :
    adjust hp F W n = adjust hp F V n := by
  have he (j : ℕ) (hj : j ∈ range n) :
      F j (observe hp s (W (n-(j+1)))) = F j (observe hp s (V (n-(j+1)))) := by
    obtain ⟨c,hc⟩ := e (n-(j+1)) (Nat.sub_le ..)
    rw [hc,map_sub,map_smul,observe_one,map_sub,map_smul,h j (mem_range.mp hj),smul_zero,sub_zero]
  obtain ⟨c,hc⟩ := e n le_rfl
  rw [adjust,adjust,mean,mean,sum_congr rfl he,hc,map_sub,map_smul,
    (Hilbert.sample q hp).law_one,smul_eq_mul,mul_one,add_smul,add_smul,sub_smul]
  abel

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
