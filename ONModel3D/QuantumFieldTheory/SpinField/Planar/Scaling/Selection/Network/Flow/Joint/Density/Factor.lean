module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Far

/-! Cancel the geometric weight of a paid shell before sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open Module

variable {κ P ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace P]
    {F : Frame κ} {o : F.Tables} (u : Wide)
    (x : (ι → ℝ) → Table.Map F.Tone) (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (S : F.Quantity o (P × ℕ)) (c : Weight P)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)

def factor (n : ℕ) :=
  sample D M (fun z => F.ratio.val^n * scalar o u x G n z)

theorem factor_flat (n : ℕ) : factor u x D M (F.flat o) n = 1 := by
  have he (z : ι → ℝ) : F.ratio.val^n * scalar o u x (F.flat o) n z = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ F.ratio.property.ne')
  unfold factor
  simp only [he,sample_const,one_smul]

def weighted : F.Quantity o (P × ℕ) :=
  (F.scale S (c.pull Prod.fst measurable_fst) (fun p => F.puff p.2) F.measurable_puff).weigh
    (G.pull Prod.snd measurable_snd) (Symbol.pull_one hG _ _)

def Funded (p : P) : Prop :=
  ∀ n, Weight.Pays S.weight (c.pull Prod.fst measurable_fst) (fun q => F.puff q.2) F.bound (p,n)

theorem weighted_form {p : P} (hp : Funded S c p) (n : ℕ) (V : Family → ℝ) :
    (1/2:ℝ)^n * (weighted S c G hG).form V (p,n) =
      (F.ratio.val^n * G.form V n) * S.form V (p,n) := by
  change (1/2:ℝ)^n * ((F.scale S (c.pull Prod.fst measurable_fst)
    (fun b => F.puff b.2) F.measurable_puff).form V (p,n) * G.form V n) = _
  rw [paid V S _ _ _ _ (hp n)]
  have he : (1/2:ℝ)^n * 2^n = 1 := by
    rw [← mul_pow,div_mul_cancel₀ _ two_ne_zero,one_pow]
  change (1/2:ℝ)^n * (2^n * F.ratio.val^n * S.form V (p,n) * G.form V n) = _
  rw [← mul_assoc,← mul_assoc,← mul_assoc,he,one_mul]
  ac_rfl

variable {u x} (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

include hx h₀ in
theorem tally {p : P} (hp : Funded S c p) (μ : Dual ℝ (Separated.Quotient D M)) :
    HasSum (fun n => μ (factor u x D M G n * read o u x D M S (p,n)))
      (μ (read o u x D M (F.tally S c G hG) p)) := by
  refine (terms D M hx h₀ (weighted S c G hG) (c := c) rfl p μ).congr_fun fun n => ?_
  have hv := analytic o u hx h₀ G n
  have hw := analytic o u hx h₀ S (p,n)
  have h : AnalyticAt ℝ (fun z => F.ratio.val^n * scalar o u x G n z) 0 :=
    analyticAt_const.mul hv
  refine congrArg μ ((sample_mul D M h hw).symm.trans (congrArg (sample D M) (funext fun z => ?_)))
  exact (weighted_form S c G hG hp n (chart o u x z)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
