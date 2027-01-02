module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Refinement.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Price

/-! Read the same finite jet at any sufficiently mild argument. Its scalar coordinate is exactly the composed unweighted table entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Refinement

open Filter Network Meet Finset Real WordJet PowerSeries
open Meet.Weight (actual start Room)
open Magnetic.Word.Layer (load chart)
open scoped Classical Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {C₀ H β : ℝ} {A w : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → X → Direction} {a : Arm.Rate}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone}
    {U : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}

variable (h : Arm.Stage l F A N p r a C₀ H) (hr : Room l w A N)
    (hm : Layer.Matches l (chart F) A N (Layer.weigh F β (Arm.layers p)) v C₀)
    (hz : Layer.Records l F β A r z)

include h hr hm hz

theorem moving (k : ℕ) :
    ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s),
      ∀ T : FormalMultilinearSeries ℝ X X, T 0 = 0 → Rebase.price T k ≤ exp (c*j) →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ i ≤ k,
      |coeff i (Lag.replace T (p s j t) x) -
        load F β t * (Magnetic.raw (chart F) z A N v s).comp T i (fun _ => x) t| ≤
          exp (-c*j) := by
  obtain ⟨D,hD,c,hc,he⟩ := uniform h hr hm hz k
  refine ⟨D,hD,c/2,half_pos hc,?_⟩
  filter_upwards [he] with s hs t ht j hj T hT hprice x hx i hi
  have ha := Rebase.difference T (exp_pos _).le (hs t ht j hj) hx
  rw [← argument hT s t i x,← map_sub]
  refine le_trans ?_ (ha.trans ((mul_le_mul_of_nonneg_right hprice (exp_pos _).le).trans_eq ?_))
  · simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm k 1 hi (Lag.replace T (p s j t) x -
        Lag.replace T (scalar β (Magnetic.raw (chart F) z A N v) s t) x)
  rw [← exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Refinement
end
