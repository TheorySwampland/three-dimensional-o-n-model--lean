module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Weak

/-! A scalar test of a prediction. The integral for two copies
with common angles measures the energy of the conditional
expectation. A competing reading uses only the thinner set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {X Y : Reading} {H D : Set Site}

def replica (D : Set Site) (X : Reading) :=
  ∫ z, X z.1 * X z.2 ∂jointDraw D

def objective (X Y : Reading) :=
  2 * (∫ σ, X σ * Y σ ∂vacuum) - (∫ σ, Y σ * Y σ ∂vacuum)

theorem Valid.mul (hx : Valid X) (hy : Valid Y) :
    Valid (fun σ => X σ * Y σ) :=
  ⟨hx.1.mul hy.1,fun σ => ⟨mul_nonneg (hx.2 σ).1 (hy.2 σ).1,
    (mul_le_of_le_one_right (hx.2 σ).1 (hy.2 σ).2).trans (hx.2 σ).2⟩⟩

theorem inner_predict (hx : Valid X) (hy : Valid Y) (hs : DependsOn Y D) :
    (∫ σ, predictOld D X σ * Y σ ∂vacuum) = ∫ σ, X σ * Y σ ∂vacuum := by
  have ht := orthogonal hx hy hs
  unfold against at ht
  simp_rw [sub_mul] at ht
  rw [integral_sub ((hx.mul hy).int vacuum) (((predictOld_valid D hx).mul hy).int vacuum)] at ht
  exact (sub_eq_zero.mp ht).symm

theorem replica_eq (D : Set Site) (hx : Valid X) :
    replica D X = ∫ σ, predictOld D X σ * predictOld D X σ ∂vacuum := by
  have hi : Integrable (fun z => X z.1 * X z.2) (jointDraw D) := by
    refine .of_bound ((hx.1.comp measurable_fst).mul
      (hx.1.comp measurable_snd)).aestronglyMeasurable 1 (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hx.abs _)).trans (hx.abs _)
  rw [replica,jointDraw,Measure.integral_compProd hi,
    inner_predict hx (predictOld_valid D hx) (predictOld_on ..)]
  exact integral_congr_ae (.of_forall fun σ => integral_const_mul (μ := redraw D σ) (X σ) X)

theorem replica_error (hd : H ⊆ D) (hx : Valid X) (hy : Valid Y)
    (hs : DependsOn Y H) {ε : ℝ} (hε : 0 < ε) :
    ε * loss vacuum (predictOld H X) Y ≤ ε^2/4 + replica D X - objective X Y := by
  refine (mul_le_mul_of_nonneg_left (nested_loss hd hx hy hs) hε.le).trans ?_
  let Z := predictOld D X
  have hz := predictOld_valid D hx
  have h₁ := (hz.mul hz).int vacuum
  have h₂ := (hz.mul hy).int vacuum
  have h₃ := (hy.mul hy).int vacuum
  have hc : Integrable (fun _ : Spin => ε^2/4) vacuum := integrable_const _
  have hi := integral_mono (((hz.gap hy).int vacuum).const_mul ε)
    (((hc.add h₁).sub (h₂.const_mul 2)).add h₃) fun σ => by
      change ε * |Z σ - Y σ| ≤ ε^2/4 + Z σ * Z σ - 2 * (Z σ * Y σ) + Y σ * Y σ
      nlinarith only [sq_nonneg (ε/2 - |Z σ - Y σ|),sq_abs (Z σ - Y σ)]
  rw [integral_const_mul,integral_add' ((hc.add h₁).sub (h₂.const_mul 2)) h₃,
    integral_sub' (hc.add h₁) (h₂.const_mul 2),integral_add' hc h₁,integral_const,
    probReal_univ,one_smul,integral_const_mul,inner_predict hx hy (hs.mono hd)] at hi
  rw [replica_eq D hx,objective,loss]
  exact hi.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
