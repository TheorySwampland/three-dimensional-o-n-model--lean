module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Continuous
import Mathlib.Tactic

/-! The divided derivative depends only on the visible coordinates, even at zero hidden amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}

open FixedCenter.Large.Sign (Blind flip_flip flip_other)

variable {I : Type}

theorem undo (ε δ : I → ℤˣ) : ε * δ * δ = ε := by
  funext i
  rcases Int.units_eq_one_or (δ i) with h | h <;> simp [h]

theorem axis_flip (σ : I → Spin N) (δ : I → ℤˣ) (i : I) :
    axis (flip 0 δ σ) i = bit i δ * axis σ i := FixedCenter.Large.Sign.flip_hidden _ _ _

theorem val_flip (σ : I → Spin N) (ε δ : I → ℤˣ) (i : I) :
    val i (flip 0 δ σ) (ε * δ) = val i σ ε := by
  change axis (flip 0 (ε * δ) (flip 0 δ σ)) i = axis (flip 0 ε σ) i
  rw [FixedCenter.Large.Sign.flip_flip,undo]

variable (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (ε δ : T → ℤˣ) (i : T)

omit [AddCommGroup T] [DecidableEq T] in
theorem sample_flip : sample (flip 0 δ σ) (ε * δ) = sample σ ε := by
  rw [sample,FixedCenter.Large.Sign.flip_flip,undo,sample]

omit [AddCommGroup T] [DecidableEq T] in
theorem total_flip : total (flip 0 δ σ) (ε * δ) = total σ ε := by
  simp only [total, val_flip]

omit [AddCommGroup T] [DecidableEq T] in
theorem rest_flip : rest i (flip 0 δ σ) (ε * δ) = rest i σ ε := by
  rw [rest, total_flip, val_flip, rest]

theorem source_flip : source β p h i (flip 0 δ σ) (ε * δ) = source β p h i σ ε := by
  simp only [source, val_flip]

theorem response_flip : response β p h i (flip 0 δ σ) (ε * δ) = response β p h i σ ε := by
  rw [response,source_flip,axis_flip,mul_assoc,bit,ratio_scaled,response]

theorem weight_flip : weight β p h i (flip 0 δ σ) (ε * δ) = weight β p h i σ ε := by
  rw [weight,source_flip,response_flip,weight]

theorem raw_flip : raw β p h i (flip 0 δ σ) (ε * δ) = bit i δ * raw β p h i σ ε := by
  rw [raw,bit_mul,source_flip,raw]
  ring

omit [AddCommGroup T] [DecidableEq T] in
theorem cross_flip : cross i (flip 0 δ σ) (ε * δ) = bit i δ * cross i σ ε := by
  rw [cross,bit_mul,rest_flip,cross]
  ring

omit [AddCommGroup T] [DecidableEq T] in
theorem reduced_flip : reduced i (flip 0 δ σ) (ε * δ) = reduced i σ ε := by
  rw [reduced,sample_flip,axis_flip,cross_flip,mul_mul_mul_comm,← sq,bit_sq,one_mul,reduced]

theorem direct_flip (hc : c ≠ 0) :
    direct β p h c i (flip 0 δ σ) (ε * δ) = direct β p h c i σ ε := by
  rw [direct,along_other hc,flip_other _ _ _ hc,response_flip,rest_flip,direct]

omit [AddCommGroup T] in
theorem cov_flip (H : (T → Spin N) → ℝ) (X Y : (T → ℤˣ) → ℝ) :
    cov H (flip 0 δ σ) X Y = cov H σ (fun ε => X (ε * δ)) (fun ε => Y (ε * δ)) := by
  simp only [cov, mean_flip]

theorem blind_f (hc : c ≠ 0) : Blind (0 : Fin N) (fun σ => f β p h c σ i) := by
  intro δ σ
  dsimp only [f]
  rw [mean_flip, flip_other _ _ _ hc, cov_flip, cov_flip]
  simp only [direct_flip β p h _ _ _ _ hc, reduced_flip,weight_flip,cross_flip,raw_flip]
  rw [cov_mul, cov_comm _ _ (cross i σ), cov_mul, cov_comm _ _ (raw β p h i σ), ← mul_assoc,
    ← sq,bit_sq,one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
