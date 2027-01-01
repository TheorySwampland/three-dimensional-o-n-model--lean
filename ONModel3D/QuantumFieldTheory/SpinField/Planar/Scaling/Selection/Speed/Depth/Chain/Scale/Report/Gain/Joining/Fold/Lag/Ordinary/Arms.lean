module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Close

/-! Read the physical finite expansion with one scale for both factors of each cut. The sampled level belongs to the ordinary series at the lower endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology Ring

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ} {d : ℕ → X} {v : Family ℕ X X}
    {D : ℕ → Family ℕ X (Table.Map (ℕ × (ι × ι)))}
    {U : ℕ → Family ℕ X (X →L[ℝ] (ι → ℝ))}
    {S : Family ℕ X (Flow.Seq (X →L[ℝ] (ι → ℝ)))}

def shiftedSum (k : ℕ) (D : ℕ → Family ℕ X (Table.Map (ℕ × (ι × ι))))
    (U : ℕ → Family ℕ X (X →L[ℝ] (ι → ℝ))) (J : ℕ → ℕ)
    (s n : ℕ) (x y : X) (a : ι) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (J s), ∑ b,
    ((1/2:ℝ)^j * ((1/2:ℝ)^j * D (j*k+k) s i (fun _ => x) (j,a,b))) *
      U (j*k+k) s (n-i) (fun _ => x) y b

theorem shifted_apply (J : ℕ → ℕ) (s n : ℕ) (x y : X) (a : ι) :
    partialRow k (level_operator ι) D U J n (s,x) y a = shiftedSum k D U J s n x y a := by
  simp only [partialRow,along,shiftedSum,_root_.sum_apply,Finset.sum_apply,
    ContinuousLinearMap.comp_apply,_root_.smul_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Flow.apply_eq_sum,mul_sum]
  exact sum_congr rfl fun b _ => by simp only [lag_entry,mul_assoc]

theorem measured_window (hw : PositiveScale l w)
    (h : ∀ n N, ∀ᶠ b in atTop, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) (a : ι),
      |U 0 s n (fun _ => x) y a - shiftedSum k D U (fun s => 2*depth w b s) s n x y a| ≤
        C * ‖w s ^ N * ‖x‖ ^ n‖ * ‖y‖) :
    Measured l w k (level_operator ι) D U := by
  intro n N
  obtain ⟨b,hb,C,hC,he⟩ := ((geometric_depth hw N).and (h n N)).exists
  refine ⟨depth w b,hb,IsBigO.of_bound C ?_⟩
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  filter_upwards [ht.eventually he] with z hz
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) fun y => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg y))).mpr
    fun a => ?_
  rw [_root_.sub_apply,Pi.sub_apply,Real.norm_eq_abs]
  rcases z with ⟨s,x⟩
  rw [shifted_apply]
  exact hz x y a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
