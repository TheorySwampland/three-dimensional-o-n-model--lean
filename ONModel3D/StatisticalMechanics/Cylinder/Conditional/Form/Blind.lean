module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Continuity
import Mathlib.Tactic

/-! The divided derivative depends only on the visible projection.
Under simultaneous change of the reference signs, the two odd
factors of the last covariance acquire the same sign. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

open FixedCenter.Large.Sign (flip_other)

variable (d : T → T → ℝ) (w : T → ℝ) (β : ℝ) (p : Site →+ T) (h : ℝ)
  (σ : T → Spin N) (ε δ : T → ℤˣ) (i : T)

omit [AddCommGroup T] [DecidableEq T] in
theorem sample_flip : sample d w (flip 0 δ σ) (ε * δ) = sample d w σ ε := by
  rw [sample,FixedCenter.Large.Sign.flip_flip,undo,sample]

omit [AddCommGroup T] [DecidableEq T] in
theorem rest_flip : rest d w i (flip 0 δ σ) (ε * δ) = rest d w i σ ε := by
  simp only [rest,total,val_flip]

omit [AddCommGroup T] [DecidableEq T] in
theorem cross_flip : cross d w i (flip 0 δ σ) (ε * δ) = bit i δ * cross d w i σ ε := by
  rw [cross,bit_mul,rest_flip,cross]
  ring

omit [AddCommGroup T] [DecidableEq T] in
theorem reduced_flip : reduced d w i (flip 0 δ σ) (ε * δ) = reduced d w i σ ε := by
  rw [reduced,sample_flip,axis_flip,cross_flip,mul_mul_mul_comm,← sq,bit_sq,one_mul,reduced]

theorem direct_flip (hc : c ≠ 0) :
    direct d w β p h c i (flip 0 δ σ) (ε * δ) = direct d w β p h c i σ ε := by
  simp only [direct,along,flip_other _ _ _ hc,response_flip,rest_flip]

theorem blind_f (hc : c ≠ 0) : Blind (0 : Fin N) (fun σ => f d w β p h c σ i) := by
  intro u τ
  dsimp only [f]
  rw [mean_flip,flip_other _ _ _ hc,cov_flip,cov_flip]
  simp only [direct_flip d w β p h _ _ _ _ hc,reduced_flip,weight_flip,cross_flip,raw_flip]
  rw [cov_mul,cov_comm _ _ (cross d w i τ),cov_mul,cov_comm _ _ (raw β p h i τ),
    ← mul_assoc,← sq,bit_sq,one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
