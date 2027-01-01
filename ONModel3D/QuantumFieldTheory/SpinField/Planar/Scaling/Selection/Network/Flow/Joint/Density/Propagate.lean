module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Release
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Factor
import Mathlib.Tactic.NormNum

/-! Both choices of radial power give the weak sum of the full marked propagation matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Matrix Classical

variable {κ ι J : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {o : F.Tables} {u : Wide}
    {x : (ι → ℝ) → Table.Map F.Tone}
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (π : Separated.Quotient D M →ₐ[ℝ] J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (S : F.Quantity o (κ × κ)) (hs : S.weight = Weight.one)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
private theorem pay (F : Frame κ) (n : ℕ) :
    F.release n * F.rung (n+1) = F.ratio.val^n := by
  have hn : 4^n * F.ratio.val^(3*(n+1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ F.ratio.property.ne')
  rw [Frame.release,Frame.rung,mul_assoc,inv_mul_cancel₀ hn,mul_one]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
include hx h₀ in
theorem scalar_factor (n : ℕ) : π (factor u x D M G n) =
    F.ratio.val^n • π (read o u x D M G n) := by
  rw [factor,sample_mul D M analyticAt_const (analytic o u hx h₀ G n),sample_const,
    map_mul,map_smul,map_one,smul_mul_assoc,one_mul]
  rfl

include hx h₀ in
set_option maxHeartbeats 1100000 in
theorem propagator (hp : F.Paid N F.bound) (i j : κ) :
    Sums (fun n => π (factor u x D M G n) *
        (bridgeMatrix F (fun w => π (sample D M (Mark.datum o u x w))) (n+1) *
          matrixRead D M π u x S) i j)
      (matrixRead D M π u x (F.propagator (F.rungs S hs) rfl G hG) i j) := by
  let L := F.rungs S hs
  let T := (L.pull (fun q : (κ × κ) × ℕ => (q.2,q.1)) .of_discrete).times
    (G.pull Prod.snd .of_discrete) rfl (Symbol.pull_one hG _ _)
  have he (n) : read o u x D M T ((i,j),n) =
      read o u x D M L (n,i,j) * read o u x D M G n :=
    sample_mul D M (analytic o u hx h₀ L (n,i,j)) (analytic o u hx h₀ G n)
  intro μ
  refine (released D M hx h₀ T rfl (i,j) (μ.comp π.toLinearMap)).congr_fun fun n => ?_
  dsimp only
  rw [he,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul π,scalar_factor D M π hx h₀]
  unfold L
  rw [rung_read D M π hx h₀ hp,smul_mul_assoc,smul_mul_assoc]
  simp only [map_smul,smul_eq_mul,mul_comm (π (read o u x D M G n)),← mul_assoc,pay]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
