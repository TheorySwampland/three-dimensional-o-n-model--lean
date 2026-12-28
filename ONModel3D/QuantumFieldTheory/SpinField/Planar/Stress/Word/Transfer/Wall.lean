module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio

/-! Uniform doubled-product bounds from the wall comparison and single-slot predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {m r : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}
  {X : ℕ → Fin m → Observable}

private theorem reflected_bounded {Y : Observable} (n : Normal)
    (hY : IsBoundedObservable Y) : IsBoundedObservable (n.reflect 0 Y) := by
  obtain ⟨hm, M, hb⟩ := hY
  exact ⟨hm.comp (Measurable.of_eval fun u => measurable_pi_apply (n.mirror 0 u)),
    M, fun σ => hb (σ ∘ n.mirror 0)⟩

private theorem reflected_support {Y : Observable} (n : Normal)
    (hY : DependsOn Y (box r : Set Site)) : DependsOn (n.reflect 0 Y) (box r : Set Site) := by
  intro σ τ he
  refine hY fun u hu => he (n.mirror 0 u) ?_
  have h := (n.mirror_isometry 0).dist_eq u 0
  have hz : n.mirror 0 0 = 0 := by simp
  rw [hz, dist_zero_right, dist_zero_right] at h
  exact mem_box_norm.mpr (h.trans_le (mem_box_norm.mp hu))

private def repeatBound (E : Fin m → ℝ) (S : Finset (Fin m)) : S ⊕ S → ℝ :=
  Sum.elim (fun i => E i) (fun i => E i)

private theorem doubled_estimate {Y : Fin m → Observable} {E : Fin m → ℝ}
    (hY : ∀ i, IsBoundedObservable (Y i)) (hs : ∀ i, DependsOn (Y i) (box r : Set Site))
    (hb : ∀ i, prediction (Y i) r ≤ E i) (n : Normal) (S : Finset (Fin m)) (i : S ⊕ S) :
    IsBoundedObservable (doubledReading n Y S i) ∧
      DependsOn (doubledReading n Y S i) (box r : Set Site) ∧
      prediction (doubledReading n Y S i) r ≤ repeatBound E S i := by
  cases i with
  | inl j => exact ⟨hY j, hs j, hb j⟩
  | inr j =>
    refine ⟨reflected_bounded n (hY j), reflected_support n (hs j), ?_⟩
    exact (prediction_mirror (Y j) r n).trans_le (hb j)

/-- Uniformity on every compact set and for every normal follows by choosing
one common comparison radius before selecting the two groups. -/
theorem squareBound_of_wall (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν)
    (ha : Vanishing a) (hX : ∀ k i, IsBoundedObservable (X k i))
    (hs : ∀ {ρ : ℝ} {p : ℕ → ℕ}, 0 < ρ →
      Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ) →
      ∀ᶠ k in atTop, ∀ i, DependsOn (X k i) (box (p k) : Set Site))
    (hb : ∀ {ρ : ℝ} {p : ℕ → ℕ}, 0 < ρ →
      Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ) →
      ∀ i, ∃ E : ℝ, 0 < E ∧ ∀ᶠ k in atTop, prediction (X k i) (p k) ≤ E) :
    SquareBound ν a X := by
  intro C ρ hC hρ S
  let N := Fintype.card (S ⊕ S)
  obtain ⟨t, ht, hsep⟩ := exists_apart_radius (compact_enclosed (ι := Fin N) hC ρ)
    (fun _ h => Enclosed.inj h hρ)
  obtain ⟨hu, hp⟩ := floor_radius ha ht
  obtain ⟨D, hD, hwall⟩ := hw N
  choose E hE he using hb ht hp
  let B := pack (repeatBound E S)
  have hB (i : Fin N) : 0 < B i := by
    dsimp only [B, pack, Function.comp_apply, repeatBound]
    cases (Fintype.equivFin (S ⊕ S)).symm i with
    | inl j => exact hE j
    | inr j => exact hE j
  refine ⟨D * ∏ i, B i, mul_nonneg hD.le (Finset.prod_nonneg fun i _ => (hB i).le), ?_⟩
  filter_upwards [hu.eventually hwall, hu.eventually (eventually_gt_atTop 0), hs ht hp,
    eventually_all.mpr he] with k hk hr hsk hek y hy n
  have h := doubled_estimate (hX k) hsk hek n S
  let e := (Fintype.equivFin (S ⊕ S)).symm
  have hsep' := hsep (a k) y hy
  have hw' := (hk y hsep').estimate (X := pack (doubledReading n (X k) S)) hν hr hsep'
    (fun i => (h (e i)).1) (fun i => (h (e i)).2.1)
  refine (le_abs_self _).trans (hw'.trans (mul_le_mul_of_nonneg_left ?_ hD.le))
  exact Finset.prod_le_prod₀ (fun i _ => prediction_nonneg _ _) (fun i _ => (h (e i)).2.2)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
