module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Gather
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Normalize

/-! Conjugation of a period through the response carries all weighted
inverse powers at once, including the first long step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Network
open scoped Topology Ring

variable {X G K V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : X →L[ℝ] G} {A : G →L[ℝ] G} {B : X →L[ℝ] X}

private theorem commute_power (h : A.comp R = R.comp B) (k : ℕ) :
    (A ^ k).comp R = R.comp (B ^ k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ,pow_succ,ContinuousLinearMap.mul_def,ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc,h,← ContinuousLinearMap.comp_assoc,ih,
      ContinuousLinearMap.comp_assoc]

private theorem commute_inverse (h : A.comp R = R.comp B) (hA : IsUnit A) (hB : IsUnit B) :
    (A⁻¹ʳ).comp R = R.comp B⁻¹ʳ := by
  have ha : (A⁻¹ʳ).comp A = ContinuousLinearMap.id ℝ G := Ring.inverse_mul_cancel _ hA
  have hb : B.comp B⁻¹ʳ = ContinuousLinearMap.id ℝ X := Ring.mul_inverse_cancel _ hB
  calc
    _ = (A⁻¹ʳ).comp (R.comp (B.comp B⁻¹ʳ)) := by rw [hb]; rfl
    _ = R.comp B⁻¹ʳ := by
      rw [← ContinuousLinearMap.comp_assoc R,← h,ContinuousLinearMap.comp_assoc A,
        ← ContinuousLinearMap.comp_assoc,ha]
      rfl

/-- One long step spans k letter periods. -/
def period_power (k : ℕ) (A : G →L[ℝ] G) : Flow.Seq (G →L[ℝ] G) :=
  Flow.powers (1/2) (Flow.carry k A)

private theorem half_unit (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    |(1/2:ℝ)| * ‖(1 : G →L[ℝ] G)‖ < 1 := by
  have h : ‖(1 : G →L[ℝ] G)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/2)).trans_lt (by norm_num)

theorem period_power_analytic [CompleteSpace G] (k : ℕ) :
    AnalyticAt ℝ (period_power (G := G) k) 0 :=
  Flow.powers_carry (half_unit G)

private theorem carry_near [CompleteSpace G] (k : ℕ) :
    ∀ᶠ A : G →L[ℝ] G in 𝓝 0, IsUnit (1+A) ∧ |(1/2:ℝ)| * ‖Flow.carry k A‖ < 1 := by
  have h : Tendsto (fun A : G →L[ℝ] G => 1+A) (𝓝 0) (𝓝 1) := by
    have h₀ : Tendsto (fun x : G →L[ℝ] G => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : G →L[ℝ] G))).add h₀
  have hc := (Flow.carry_analytic (W := G) k).continuousAt.tendsto
  rw [Flow.carry_zero] at hc
  exact (h.eventually (Units.isOpen.mem_nhds isUnit_one)).and
    ((hc.norm.const_mul _).eventually_lt_const (half_unit G))

abbrev BasisPair (X G : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] := (X →L[ℝ] G) × (X →L[ℝ] X)

def conjugate (J : X ≃L[ℝ] G) : BasisPair X G → G →L[ℝ] G :=
  Chart.drift (ContinuousLinearMap.id ℝ G) J Prod.fst Prod.snd

theorem conjugate_base (J : X ≃L[ℝ] G) : conjugate J (J.toContinuousLinearMap,0) = 0 :=
  Chart.drift_zero _ _ _ rfl

theorem conjugate_rule [CompleteSpace X] (J : X ≃L[ℝ] G) :
    AnalyticAt ℝ (conjugate J) (J.toContinuousLinearMap,0) ∧
    ∀ᶠ y in 𝓝 (J.toContinuousLinearMap,(0 : X →L[ℝ] X)), (conjugate J y).comp y.1 = y.1.comp y.2 := by
  obtain ⟨_,h,h'⟩ := Chart.normalize (A := Prod.fst) (M := Prod.snd)
    (o := (J.toContinuousLinearMap,(0 : X →L[ℝ] X)))
    (P := ContinuousLinearMap.id ℝ G) (J := J) analyticAt_fst analyticAt_snd rfl
  exact ⟨h,h'.mono fun _ hy => hy.2⟩

theorem conjugate_powers [CompleteSpace X] [CompleteSpace G] (J : X ≃L[ℝ] G) (k : ℕ) :
    ∀ᶠ y in 𝓝 (J.toContinuousLinearMap,(0 : X →L[ℝ] X)), ∀ n,
      (period_power k (conjugate J y) n).comp y.1 = y.1.comp (period_power k y.2 n) := by
  obtain ⟨h,he⟩ := conjugate_rule J
  have ht := h.continuousAt.tendsto
  rw [conjugate_base] at ht
  have hs : Tendsto Prod.snd (𝓝 (J.toContinuousLinearMap,(0 : X →L[ℝ] X))) (𝓝 0) :=
    continuous_snd.tendsto _
  filter_upwards [he,ht.eventually (carry_near k),hs.eventually (carry_near k)] with y hy h₁ h₂ n
  have hf : (1 + conjugate J y).comp y.1 = y.1.comp (1 + y.2) := by
    rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,hy]
    rfl
  have hi := commute_inverse hf h₁.1 h₂.1
  have hp : Flow.Seq.eval n (period_power k (conjugate J y)) =
      (1/2:ℝ)^n • (Flow.carry k (conjugate J y))^(n+1) := Flow.powers_apply h₁.2 n
  have hq : Flow.Seq.eval n (period_power k y.2) =
      (1/2:ℝ)^n • (Flow.carry k y.2)^(n+1) := Flow.powers_apply h₂.2 n
  change (Flow.Seq.eval n (period_power k (conjugate J y))).comp y.1 =
    y.1.comp (Flow.Seq.eval n (period_power k y.2))
  rw [hp,hq,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul]
  exact congrArg ((1/2:ℝ)^n • ·) (commute_power (commute_power hi k) (n+1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
