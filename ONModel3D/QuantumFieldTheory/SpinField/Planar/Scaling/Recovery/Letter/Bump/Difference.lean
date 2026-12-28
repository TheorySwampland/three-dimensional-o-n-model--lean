module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Field

/-! Split the replacement error into the change of scalar unit
and the loss of the thin boundary layer. The bound uses the
finite-volume spin law at its original boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump

open MeasureTheory StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s t Λ : Finset Site} {c i : Site} {L : ℕ}
    {w : Site → ℝ} {V : ℝ}

def discrepancy (V x y : ℝ) := |1 - V * Real.sqrt x| + V * Real.sqrt (x-y)

private theorem split (ν : ProbabilityMeasure Ω) (L : ℕ) (V : ℝ) (hs : s.Nonempty)
    (hw : ∀ x ∈ t, w x = 1) (k : Fin 2) (σ : Ω) :
    Signal.field s (fun _ => Piece.coefficient ν L s) k σ -
        Signal.field s (fun x => unit ν L V * w x) k σ =
      (1 - V * Real.sqrt (ratio L s)) * Signal.field s (fun _ => Piece.coefficient ν L s) k σ +
        Signal.field (s \ t) (fun x => unit ν L V * (1-w x)) k σ := by
  have he : Signal.field (s \ t) (fun x => unit ν L V * (1-w x)) k σ =
      Signal.field s (fun x => unit ν L V * (1-w x)) k σ := by
    refine Finset.sum_subset Finset.sdiff_subset fun x hx hn => ?_
    have ht : x ∈ t := by
      by_contra h
      exact hn (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    simp only [hw x ht,sub_self,mul_zero,zero_mul]
  rw [he]
  simp only [Signal.field,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← scale_eq ν L V hs]
  ring

theorem difference (hν : IsFreeBoundaryState betaChi ν) (hs : s ⊆ Block.tile c L i)
    (hΛ : s ⊆ Λ) (hne : s.Nonempty) (ht : t ⊆ s) (hV : 0 ≤ V)
    (hw : ∀ x ∈ s, w x ∈ Set.Icc (0:ℝ) 1) (ho : ∀ x ∈ t, w x = 1) (k : Fin 2) :
    (∫ σ, |Signal.field s (fun _ => Piece.coefficient ν L s) k σ -
        Signal.field s (fun x => unit ν L V * w x) k σ|
      ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure) ≤
      discrepancy V (ratio L s) (ratio L t) := by
  let μ : Measure Ω := (volumeLaw betaChi Λ 0 (exterior 0)).toMeasure
  let X := Signal.field s (fun _ => Piece.coefficient ν L s) k
  let E := Signal.field (s \ t) (fun x => unit ν L V * (1-w x)) k
  let a := 1 - V * Real.sqrt (ratio L s)
  have hi : Integrable (fun σ => |a| * |X σ|) μ :=
    ((Signal.continuous_field _ _ _).abs.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have hj : Integrable (fun σ => |E σ|) μ :=
    (Signal.continuous_field _ _ _).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb : (∫ σ, |E σ| ∂μ) ≤ V * Real.sqrt (ratio L (s \ t)) := by
    refine thin hν (Finset.sdiff_subset.trans hs) (Finset.sdiff_subset.trans hΛ)
      hV (fun x hx => ?_) k
    have hn := unit_nonneg ν L hV
    have hh := hw x (Finset.mem_sdiff.mp hx).1
    rw [abs_mul,abs_of_nonneg hn,abs_of_nonneg (sub_nonneg.mpr hh.2)]
    exact mul_le_of_le_one_right hn (sub_le_self _ hh.1)
  have he : ratio L (s \ t) = ratio L s - ratio L t := by
    rw [ratio,ratio,ratio,Finset.card_sdiff_of_subset ht,
      Nat.cast_sub (Finset.card_le_card ht),sub_div]
  rw [he] at hb
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hi.add hj)
    (.of_forall fun σ => ?_)).trans ?_
  · dsimp only [Pi.add_apply]
    rw [split ν L V hne ho]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
  rw [integral_add' hi hj,integral_const_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Piece.signal_mean hν hs hΛ k)) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump
end
