module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Transport

/-! Use all registration components before extracting the velocity. Components may read and change the same graph, including the states at a shared boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Real (exp)
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η a : Wide} {s t : ℝ}

variable {V : ℝ → Label I Z → Graph → ℝ} {k : Graph → ℝ}
    {R : ℝ → Table.Map (State I Z M n)}

variable {ι : Type} {U : Finset ι} {w : State I Z M n}
    {f : ι → ℕ → N (State I Z M n)} {L : ι → ℝ → ℝ} {A B : ℝ}

theorem Reads.step (h : Reads a R t k V)
    (hs : ∀ i ∈ U, Answers (f i) R (charge a w) (k w.2.val) t (L i))
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => V r w.1 w.2.val) (∑ i ∈ U, L i s) s) :
    ∀ᶠ z : ℝ in 𝓝 0, HasSum
      (fun j => z^j * N.eval _ (∑ i ∈ U, f i j) (R (t+z)))
      (deriv (fun r => R r w) (t+z)) :=
  (Answers.sum hs).unprice (charge_pos a w).ne' (h.mono fun _ he => he w) hd

theorem Reads.velocity (h : Reads a R t k V)
    (hs : ∀ i ∈ U, Answers (f i) R (charge a w) (k w.2.val) t (L i))
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => V r w.1 w.2.val) (∑ i ∈ U, L i s) s)
    (hR : AnalyticAt ℝ R t) (hB : 0 ≤ B)
    (hf : ∀ j, ‖∑ i ∈ U, f i j‖ ≤ A * B^(j+1)) (m : ℕ) :
    ∑ j ∈ range (m+1), N.eval _ (∑ i ∈ U, f i j) (coeff t R (m-j)) =
      ((m+1:ℕ):ℝ) * coeff t R (m+1) w :=
  row hR (row_summable hB hf) (h.step hs hd) m

theorem Reads.velocity_of_cost (h : Reads a R t k V)
    (hs : ∀ i ∈ U, Answers (f i) R (charge a w) (k w.2.val) t (L i))
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => V r w.1 w.2.val) (∑ i ∈ U, L i s) s)
    (hR : AnalyticAt ℝ R t) (hB : 0 ≤ B)
    {cost : ι → ℝ} (hC : ∑ i ∈ U, cost i ≤ A)
    (hf : ∀ i ∈ U, ∀ j, ‖f i j‖ ≤ cost i * B^(j+1)) (m : ℕ) :
    ∑ j ∈ range (m+1), N.eval _ (∑ i ∈ U, f i j) (coeff t R (m-j)) =
      ((m+1:ℕ):ℝ) * coeff t R (m+1) w := by
  refine h.velocity hs hd hR hB (A := A) (fun j => ?_) m
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => hf i hi j).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hC (pow_nonneg hB _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
