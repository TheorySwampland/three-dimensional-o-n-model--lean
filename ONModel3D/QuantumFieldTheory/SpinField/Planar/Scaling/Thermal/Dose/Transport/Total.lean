module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Live
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Count

/-! Bound the prediction at a common radius using the largest live
term. Fixed-order counting affects the constant, independently of the
lattice positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K n : ℕ} {x : I → LatticeBond} {z : I}
  {q : I → Prop} [DecidablePred q] {flag : Bool} {j : Fin 2}
  {g : I → I} {c a D : ℝ}

omit [DecidablePred q] in
theorem live_nonempty (g : I → I) (q : I → Prop) (K : ℕ) :
    (live g q K).Nonempty := by
  let p : Choice I := ⟨∅,default⟩
  have he : p.2.parts = ∅ :=
    StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.parts_empty _
  let i : I := Classical.arbitrary I
  have hi : i ∈ Cumulant.residual g p.1 (g i) :=
    mem_residual.mpr ⟨notMem_empty _,rfl⟩
  refine ⟨p,mem_filter.mpr ⟨mem_choices.mpr (fun A hA => ?_),
    ⟨_,mem_leftover.mpr ⟨ne_empty_iff_nonempty.mpr ⟨i,hi⟩,g i,rfl⟩⟩⟩⟩
  rw [he] at hA
  exact (notMem_empty _ hA).elim

omit [Nonempty I] in
theorem live_count (g : I → I) (q : I → Prop) (hK : Fintype.card I ≤ K) :
    ((live g q K).card : ℝ) ≤ Induction.count K := by
  have hs : live g q K ⊆ choices g (fun _ => True) K := by
    intro p hp
    have h := mem_choices.mp (mem_filter.mp hp).1
    exact mem_choices.mpr fun A hA => ⟨fun _ _ => trivial,(h A hA).2⟩
  unfold Induction.count
  exact_mod_cast (card_le_card hs).trans (Induction.number g hK)

theorem total (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < c) (hw : Cost betaChi (box (4*n)) (box n) (cubeWall (4*n)) c)
    (hn : 0 < n) (hK : Fintype.card I = K) (hd : ∀ i, gap (x i) (x z) ≤ n)
    (h : ∀ p ∈ live g q K, ∃ t : Cumulant.Tree I, t.Fits univ ∧
      |coeff ν T M R x p| * prediction (piece ν T M R K x q flag j z g p.1) n ≤
        D^Fintype.card I * t.product R a x univ * price ν R n (legs q flag univ)) :
    ∃ t : Cumulant.Tree I, t.Fits univ ∧
      prediction (body ν T M R K x q flag j univ z) n ≤
        ((1+c) * Induction.count K * D^K) * t.product R a x univ *
          price ν R n (legs q flag univ) := by
  let F := fun p => |coeff ν T M R x p| *
    prediction (piece ν T M R K x q flag j z g p.1) n
  obtain ⟨p,hp,hmax⟩ := exists_max_image (live g q K) F (live_nonempty g q K)
  obtain ⟨t,ht,hb⟩ := h p hp
  rw [hK] at hb
  have h₁ := sum_le_card_nsmul _ _ _ hmax
  rw [nsmul_eq_mul] at h₁
  have h₂ : 0 ≤ F p := mul_nonneg (abs_nonneg _) (prediction_nonneg ..)
  have h₃ := h₁.trans (mul_le_mul (live_count g q hK.le) hb h₂
    (zero_le_one.trans (Induction.count_one K)))
  refine ⟨t,ht,(live_bound hν hc hw hn hK.le hd q flag j g).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+c)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
