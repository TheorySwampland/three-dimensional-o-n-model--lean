module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Truncated
import Mathlib.Tactic.Positivity

/-! Read the actual coefficients of a moving table inside the selected windows. At degree zero its difference from the common origin costs one power of the speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

section

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move

variable {X H E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {q : Family ℕ X H}
    {A Z : Family ℕ X E} {K : H → E}

theorem quotient_origin (hw : PositiveScale l w) (hv : (fun s => origin (v s)) =O[l] w)
    (hm : Modulo l w v A Z) :
    (fun s => origin (A s) - origin (Z s)) =O[l] w := by
  have hn := hw.pos.mono fun _ h => h.le
  obtain ⟨B,hB⟩ := factor_iff.mp ((Modulo.iff_multiple hn).mp hm)
  have hb : (fun s => origin (B s)) =O[l] fun _ => (1:ℝ) := by
    simpa only [pow_zero] using! hB.bounded.term_le 0 (fun _ => (0:X))
  have hi := apply_bound hb hv
  simp only [one_mul] at hi
  have hj := hB.zero hn 1
  simp only [pow_one] at hj
  simpa only [sub_add_cancel] using! hj.add hi

theorem difference (hw : PositiveScale l w) (hv : (fun s => origin (v s)) =O[l] w)
    (hm : Modulo l w v A Z) (hz : Evaluates l w q K Z) :
    (fun s => origin (A s) - K (origin (q s))) =O[l] w := by
  let z := fun _ : ℕ × X => (0:X)
  obtain ⟨m,he⟩ := (hz.value z (isBigO_zero _ _) 1).exists
  have ht : Tendsto (fun i : ℕ => (i,(0:X))) l (l ×ˢ ⊤) := tendsto_id.prodMk tendsto_top
  have hh : (fun s => origin (Z s) - K (origin (q s))) =O[l] w := by
    simpa only [values,z,jet_at_zero,pow_one,Function.comp_def] using! he.comp_tendsto ht
  simpa only [sub_add_sub_cancel] using! (quotient_origin hw hv hm).add hh

end

section

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Move
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {P X D E : Type} [MeasurableSpace P] [Fintype P] [DiscreteMeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k d n : ℕ}
    {γ η ρ σ C : ℝ} {T : Line.Trace X P} {A : Family ℕ X (Table.Map (Line.Index P))}
    {K : ℕ → Table.Map (P × ℕ)}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 1536

def Inside (w : ℕ → ℝ) (b : ℕ → ℕ) (s : ℕ) (t : ℤ) : Prop :=
  |(t:ℝ)| ≤ (b s:ℝ) * window w s

def Aligned (l : Filter ℕ) (w : ℕ → ℝ) (b m : ℕ → ℕ) (ρ σ : ℝ)
    (A : Family ℕ X (Table.Map (Line.Index P))) (T : Line.Trace X P) : Prop :=
  ∀ n, ∀ᶠ s in l, ∀ (x : X) (t : ℤ) (j : ℕ), Inside w b s t → j < depth w (b s) s →
    sample P t j (A s n (fun _ => x)) = Line.fee ρ σ t j • traceAt T s (m s) x t j n

theorem align_at (h : Line.Reads l w ρ σ A T) (B : ℕ) :
    ∀ᶠ s in l, ∀ M n, n ≤ M → ∀ (x : X) (t : ℤ) (j : ℕ),
      |(t:ℝ)| ≤ (B:ℝ) * window w s → j < depth w B s →
      sample P t j (A s n (fun _ => x)) = Line.fee ρ σ t j • traceAt T s M x t j n := by
  filter_upwards [h B] with s hs M n hn x t j ht hj
  refine Table.ext fun p => ?_
  refine (sample_apply _ _ _ p).trans ((hs M n hn x t p j ht (Nat.lt_ceil.mp hj).le).trans ?_)
  change _ = Line.fee ρ σ t j * traceAt T s M x t j n p
  erw [traceAt,Flow.bounded_finite]

theorem fee_pos (hρ : 0 < ρ) (hσ : 0 < σ) (t : ℤ) (j : ℕ) :
    0 < Line.fee ρ σ t j := mul_pos (pow_pos hρ _) (pow_pos hσ _)

omit [Fintype P] in
theorem Aligned.polynomial (ha : Aligned l w b m ρ σ A T) (hρ : 0 < ρ) (hσ : 0 < σ) (n : ℕ) :
    ∀ᶠ s in l, ∀ t j, Inside w b s t → j < depth w (b s) s →
      ∃ a : Coeff X (Table.Map P) n, ∀ x, a (fun _ => x) = traceAt T s (m s) x t j n := by
  filter_upwards [ha n] with s hs t j ht hj
  refine ⟨(Line.fee ρ σ t j)⁻¹ • (sample P t j).compContinuousMultilinearMap (A s n),fun x => ?_⟩
  change (Line.fee ρ σ t j)⁻¹ • sample P t j (A s n (fun _ => x)) = _
  rw [hs x t j ht hj,inv_smul_smul₀ (fee_pos hρ hσ t j).ne']

omit [Fintype P] in
theorem Aligned.initial (ha : Aligned l w b m ρ σ A T) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∀ᶠ s in l, ∀ t j, Inside w b s t → j < depth w (b s) s →
      ∀ x, traceAt T s (m s) x t j 0 = traceAt T s (m s) 0 t j 0 := by
  filter_upwards [ha.polynomial hρ hσ 0] with s hs t j ht hj x
  obtain ⟨a,h⟩ := hs t j ht hj
  rw [← h,← h,Subsingleton.elim (fun _ : Fin 0 => x) (fun _ => 0)]

omit [Fintype P] in
theorem Aligned.bounded (ha : Aligned l w b m ρ σ A T) (hb : BoundedCoeff l A)
    (hρ : 0 < ρ) (hσ : 0 < σ) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ t j, Inside w b s t → j < depth w (b s) s →
      Line.fee ρ σ t j * ‖traceAt T s (m s) x t j n‖ ≤ C := by
  obtain ⟨a,he,h⟩ := uniform_coeff hb
  refine ⟨a n,(he n).le,?_⟩
  filter_upwards [h n,ha n] with s hs ht x hx t j hi hj
  rw [← Real.norm_of_nonneg (fee_pos hρ hσ t j).le,← norm_smul,← ht x t j hi hj]
  exact (sample_le _ _ _).trans ((hs x).trans
    (mul_le_of_le_one_right (he n).le (pow_le_one₀ (norm_nonneg _) hx)))

omit [Fintype P] in
theorem Aligned.moving (ha : Aligned l w b m ρ σ A T)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1)
    (hw : PositiveScale l w)
    (he : (fun s => origin (A s) - Line.lift P hρ hσ (K s)) =O[l] w) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ t j, Inside w b s t → j < depth w (b s) s →
      Line.fee ρ σ t j * ‖traceAt T s (m s) 0 t j 0 - Boundary.level _ j (K s)‖ ≤ C*w s := by
  obtain ⟨C,hC,h⟩ := he.exists_pos
  refine ⟨C,hC.le,?_⟩
  filter_upwards [hw.pos,h.bound,ha 0] with s hp hs ht t j hi hj
  have hr : sample P t j (Line.lift P hρ hσ (K s)) =
      Line.fee ρ σ t j • Boundary.level P j (K s) := by
    refine Table.ext fun p => ?_
    rw [sample_apply,Line.lift_apply]
    change _ = _ * Boundary.level P j (K s) p
    rw [Boundary.level_apply]
  rw [Real.norm_of_nonneg hp.le] at hs
  rw [← Real.norm_of_nonneg (fee_pos hρ.1 hσ.1 t j).le,← norm_smul,smul_sub,
    ← hr,← ht 0 t j hi hj,← map_sub]
  exact (sample_le _ _ _).trans hs

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
