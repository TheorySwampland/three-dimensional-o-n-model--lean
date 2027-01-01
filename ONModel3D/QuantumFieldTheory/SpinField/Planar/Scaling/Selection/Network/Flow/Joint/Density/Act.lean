module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Datum

/-! Read finite matrix combinations of scalar and directional symbols. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Module
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J P B I : Type} [CommRing J] [Algebra ℝ J]
    [MeasurableSpace P] [MeasurableSpace B] [Fintype I]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

local notation "R₀" => Separated.Quotient D M

def word (o : F.Tables) (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone) (w : Family) :=
  π (sample D M (Mark.datum o u x w))

include hx h₀

theorem summed (S : I → F.Quantity o P) (c : Weight P) (h : ∀ i, (S i).weight = c) (p : P) :
    π (read o u x D M (Symbol.sum S c h) p) =
      ∑ i, π (read o u x D M (S i) p) := by
  rw [← map_sum]
  exact congrArg π (sample_sum D M (fun i => analytic o u hx h₀ (S i) p))

theorem result_sum (S : I → F.Quantity o (P × Fin r)) (c : Weight (P × Fin r))
    (h : ∀ i, (S i).weight = c) (p : P) :
    result D M π T u x (Symbol.sum S c h) p =
      ∑ i, result D M π T u x (S i) p := by
  simp only [result,row,summed D M π hx h₀ S c h,Finset.sum_mul]
  exact Finset.sum_comm

omit hx h₀ in
theorem constant (S : F.Quantity o P) (p : P) {g : (Fin r → ℝ) → ℝ}
    (hg : AnalyticAt ℝ g 0) (c : ℝ) (he : ∀ z, scalar o u x S p z = c * g z) :
    π (read o u x D M S p) = c • π (sample D M g) := by
  have hv := Mark.Trace.const_mul (J := R₀) (Mark.Trace.jet D M) c hg
  rw [read,funext he]
  refine (congrArg π hv).trans ?_
  rw [map_mul,AlgHom.commutes,Algebra.smul_def]
  rfl

theorem result_scale (S : F.Quantity o (P × Fin r)) (p : P) (R : F.Quantity o (B × Fin r))
    (b : B) (c : ℝ) (he : ∀ i V, S.form V (p,i) = c * R.form V (b,i)) :
    result D M π T u x S p = c • result D M π T u x R b := by
  unfold result row
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [constant D M π S _ (analytic o u hx h₀ R (b,i)) c (fun z => he i _),smul_mul_assoc]
  rfl

theorem result_product (S : F.Quantity o (P × Fin r)) (p : P) (R : F.Quantity o (B × Fin r))
    (b : B) (c : ℝ) {g : (Fin r → ℝ) → ℝ}
    (hg : AnalyticAt ℝ g 0) (he : ∀ i z,
      scalar o u x S (p,i) z = c * (g z * scalar o u x R (b,i) z)) :
    result D M π T u x S p = c • (π (sample D M g) * result D M π T u x R b) := by
  unfold result row
  rw [Finset.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr := analytic o u hx h₀ R (b,i)
  rw [constant D M π S _ (hg.mul hr) c (he i)]
  change (c • π (sample D M (fun z => g z * scalar o u x R (b,i) z))) * _ = _
  rw [sample_mul D M hg hr,map_mul,smul_mul_assoc,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
