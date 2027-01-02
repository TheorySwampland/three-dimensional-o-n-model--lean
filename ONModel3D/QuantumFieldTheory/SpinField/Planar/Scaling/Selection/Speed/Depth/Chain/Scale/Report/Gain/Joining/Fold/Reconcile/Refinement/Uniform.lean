module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Refinement.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Norm

/-! Take a common aperture and a positive decay rate for the full finite jet. All orders share the original terminal record. -/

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

private theorem all_degrees (k : ℕ) :
    ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), ∀ x : X, ‖x‖ ≤ 1 → ∀ i ≤ k,
      |coeff i (p s j t x) - coeff i (scalar β (Magnetic.raw (chart F) z A N v) s t x)| ≤
        exp (-c*j) := by
  induction k with
  | zero =>
    obtain ⟨D,hD,c,hc,he⟩ := degree h hr hm hz 0
    refine ⟨D,hD,c,hc,?_⟩
    filter_upwards [he] with s hs t ht j hj x hx i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact hs t ht j hj x hx
  | succ k ih =>
    obtain ⟨D,hD,c,hc,he⟩ := degree h hr hm hz (k+1)
    obtain ⟨D',_,c',hc',he'⟩ := ih
    refine ⟨max D D',hD.trans (le_max_left ..),min c c',lt_min hc hc',?_⟩
    filter_upwards [he,he'] with s hs hs' t ht j hj x hx i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    rcases hi.eq_or_lt with rfl|hi
    · exact (hs t ht j (mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t)
        (le_max_left ..)).trans hl,hu⟩) x hx).trans (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _)))
    exact (hs' t ht j (mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t)
      (le_max_right ..)).trans hl,hu⟩) x hx i (Nat.le_of_lt_succ hi)).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (Nat.cast_nonneg _)))

theorem uniform (k : ℕ) :
    ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), ∀ x : X, ‖x‖ ≤ 1 →
      testNorm k 1 (p s j t x - scalar β (Magnetic.raw (chart F) z A N v) s t x) ≤ exp (-c*j) := by
  obtain ⟨D,hD,c,hc,he⟩ := all_degrees h hr hm hz k
  obtain ⟨D',hD',hs⟩ := Contact.enlarge (F := F)
    (TreeJet.Adjust.save (half_lt_self hc) (k+1:ℝ)) hD
  refine ⟨D',hD.trans hD',c/2,half_pos hc,?_⟩
  filter_upwards [he] with s hp t ht j hj x hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  refine (Density.Transfer.norm_le ?_).trans (hs t j hl)
  intro i hi
  rw [map_sub]
  exact hp t ht j (mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) hD').trans hl,hu⟩) x hx i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Refinement
end
