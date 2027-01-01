module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Column

/-! Vacuum and colour normalization recover the unique leading term
from a rank-three estimate at one scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Network Network.Flow
open Mark (Space moment Dilates Interior Exterior)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {L : Space ℝ →ₗ[ℝ] ℝ} {H : Family → ℝ} {B : Spacing} {γ h : ℝ}

theorem principal {I : Family} {c : Fin 4 → ℝ} (hc : Killed H B γ I c)
    (hd : Dilates H B h) (hγ : 1 < γ*h)
    (P : Fin 2 → Family) (hp : ∀ i, Mark.Exterior (P i))
    (he : ∀ i j, H (join (P i) (center j)) = if i = j then 1 else 0)
    (hv : c 1 = 0) (hn : c ≠ 0) : c 0 ≠ 0 := by
  intro hz
  have h₂ : c 2 = 0 := by
    apply Limited.zero hγ
    simpa [hz,hv,he,mul_comm] using killed hc hd _ (hp 0)
  have h₃ : c 3 = 0 := by
    apply Limited.zero hγ
    simpa [hz,hv,he,mul_comm] using killed hc hd _ (hp 1)
  exact hn (by funext i; fin_cases i <;> simp [hz,hv,h₂,h₃])

theorem leading (hd : Dilates (moment L) B h) (hγ : 1 < γ*h) (hg : 1 < γ)
    (hh : 0 < h) (hn : moment L blank = 1) (hb : Mark.Balanced L)
    (P : Fin 2 → Family) (hp : ∀ i, Mark.Exterior (P i))
    (he : ∀ i j, moment L (join (P i) (center j)) = if i = j then 1 else 0)
    (hr : ∀ I, Mark.Interior I → Odd I.1 → ∃ c, c ≠ 0 ∧ Killed (moment L) B γ I c) :
    Letter.Period.Magnetic.Short.Leading (moment L) B γ h := by
  refine ⟨isUnit_iff_ne_zero.mpr hh.ne',fun I hI hx ho => ?_⟩
  obtain ⟨c,hc,he'⟩ := hr I ⟨hI,hx⟩ ho
  have hv := coefficient ⟨hI,hx⟩ ho hn hb hd hg he'
  have hz := principal he' hd hγ P hp he hv hc
  refine ⟨![-c 2 / c 0,-c 3 / c 0],fun O hO h₁ h₂ => ?_⟩
  have ht := (killed he' hd O ⟨hO,h₁,h₂⟩).mul (c 0)⁻¹
  apply Limited.weak
  refine Eq.mp (congrArg (Limited γ) (funext fun n => ?_)) ht
  rw [hv,Fin.sum_univ_two]
  change _ = read (moment L) B I O n - h^n *
    (-c 2 / c 0 * moment L (join O (center 0)) + -c 3 / c 0 * moment L (join O (center 1)))
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
