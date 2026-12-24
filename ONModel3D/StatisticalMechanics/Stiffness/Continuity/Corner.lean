module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Current
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Average

/-! Reflection in a face diagonal exchanges the currents of the two edges.
The reflected covariance of one current with the other is therefore a
translate of the covariance kernel of one current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState Normal)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

theorem current_covariance (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
    (i : Fin 3) (x y : Site) : covariance (current β T i x) (current β T i y) ν.toMeasure =
      Ward.pairing β ν T T i i (x - y) := by
  rw [← current_translate i x,← current_translate i y,
    covariance_translate hr (current_local i ν).memLp,← autocov_neg hr (current_local i ν).memLp,
    neg_sub,current_autocov hr hT]

theorem current_local_at (hr : IsReflectionPositiveState ν.toMeasure) (i : Fin 3) (x : Site) :
    IsLocalL2 ν.toMeasure {x,x + Pi.single i 1} (current β T i x) := by
  have h := (current_local (β := β) (T := T) i ν).pullback (θ := (x + ·)) (hr.stationary x)
  have hs : (x + ·) '' ({0,Pi.single i 1} : Set Site) = {x,x + Pi.single i 1} := by
    rw [Set.image_pair,add_zero]
  rw [hs] at h
  convert h using 1
  exact (current_translate i x).symm

variable {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)

theorem diagonal_height (x : Site) :
    (Frame.diagonal i j l hij hil hjl).normal.ht x = x i - x j := by
  change x i + (-1) * x j = _
  ring

theorem coupled_current (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
    {y : Site} (hy : 0 ≤ y i - y j) :
    Coupled (Frame.diagonal i j l hij hil hjl) ν.toMeasure (Ward.pairing β ν T T i i)
      (y - Pi.single j 1) (fun z => current β T i (z + y))
      (fun z => current β T j (z + Pi.single i 1)) where
  left z hz := by
    refine ⟨_,(Set.finite_singleton _).insert _,?_,current_local_at hr i _⟩
    rw [diagonal_height] at hz
    rintro x (rfl | rfl) <;> change 0 ≤ (Frame.diagonal i j l hij hil hjl).normal.ht _ <;>
      rw [diagonal_height] <;> simp [hij.symm] <;> omega
  right z hz := by
    refine ⟨_,(Set.finite_singleton _).insert _,?_,current_local_at hr j _⟩
    rw [diagonal_height] at hz
    rintro x (rfl | rfl) <;> change 0 ≤ (Frame.diagonal i j l hij hil hjl).normal.ht _ <;>
      rw [diagonal_height] <;> simp [hij,hij.symm] <;> omega
  cross z z' _ hz' m := by
    let n := (Frame.diagonal i j l hij hil hjl).normal
    have hv : n.v = Pi.single i 1 - Pi.single j 1 := by
      change (Pi.single i 1 + Pi.single j (-1) : Site) = _
      rw [Pi.single_neg,sub_eq_add_neg]
    have h1 : n.ht (z' + Pi.single i 1) = 1 := by
      rw [map_add,hz',diagonal_height]
      simp [hij.symm]
    have h2 : n.ht (z' + Pi.single i 1 + Pi.single j 1) = 0 := by
      rw [map_add,h1,diagonal_height]
      simp [hij]
    have hm1 : n.mirror (0 - m) (z' + Pi.single i 1) = z' + Pi.single j 1 - m • n.v := by
      rw [Normal.mirror,h1,sub_smul,sub_smul,zero_smul,one_smul,natCast_zsmul]
      nth_rewrite 2 [hv]
      abel
    have hm2 : n.mirror (0 - m) (z' + Pi.single i 1 + Pi.single j 1) =
        z' + Pi.single j 1 - m • n.v + Pi.single i 1 := by
      rw [Normal.mirror,h2,sub_zero,sub_smul,zero_smul,natCast_zsmul]
      abel
    have he : (fun σ : SpinConfiguration N => current β T j (z' + Pi.single i 1)
        (σ ∘ n.mirror (0 - m))) = current β T i (z' + Pi.single j 1 - m • n.v) := by
      funext σ
      simp only [current,Function.comp_apply,hm1,hm2]
    change covariance _ (fun σ : SpinConfiguration N => current β T j (z' + Pi.single i 1)
        (σ ∘ n.mirror (0 - m))) _ = _
    rw [he,current_covariance hr hT]
    congr 1
    abel

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
