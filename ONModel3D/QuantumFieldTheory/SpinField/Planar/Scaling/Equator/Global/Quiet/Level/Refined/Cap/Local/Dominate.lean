module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Ladder
import UniqueCFT.Entropy.Pulse.Short.Buffer
import UniqueCFT.Entropy.Pulse.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finiteness of the measured rail after any bounded preparation in
its exterior. Vacuum finiteness is needed only for the original gap.
The estimate does not require the prepared vector to be separating. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Mix (Together Admissible)
open Read.Mix (value_smul value_unit direction norm_direction)
open Refined.Blend (Prepared)
open Belt (Paid)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {P Q R : VonNeumannAlgebra H} {Ω x : H} {Y : H →L[ℂ] H}

theorem prepared_gap (w : Vacuum Ω) (hp : Approximable P) (hq : Approximable Q)
    (hl : P ≤ Q) (hc : Cyclic Q.commutant Ω) (ht : Cyclic (truncateRail Q P) Ω)
    (h : FiniteInfo Ω P Q.commutant) (hY : Y ∈ Q.commutant) (hx : ‖Y Ω‖ = 1) :
    FiniteInfo (Y Ω) P Q.commutant := by
  let b := (‖Y‖+1)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hy : (b:ℂ) • Y ∈ Q.commutant := Q.commutant.toStarSubalgebra.smul_mem hY _
  have hn : ‖(b:ℂ) • Y‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hb.le]
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖Y‖+1)).mpr (by linarith)
  have hd : Apart P Q.commutant := (show Apart Q.commutant P from anti hl).symm
  refine FiniteInfo.swap (UniqueCFT.Entropy.Pulse.Short.finite_of_matrices
    (C := mutualInfo Ω P Q.commutant / b^2) hx hp hd ?_) hx hd.symm
  intro F hf hF
  have hi : truncateRail Q P ≤ truncateRail Q F :=
    le_meet.mpr ⟨truncateRail_le ..,((le_meet.mp (le_refl (truncateRail Q P))).2.trans (anti hF))⟩
  have ha := w.truncate_approximable hq hf.approximable (hF.trans hl) hc (ht.mono hi)
  have he := finite_bound w.unit hf (hF.trans hl) ha hy hn
  rw [_root_.smul_apply,Read.Mix.value_smul _ _ hb,Read.Mix.value_unit hx] at he
  have hm := (h.swap w.unit hd).mutual_mono w.unit hF
  rw [mutual_swap w.unit hd.symm,mutual_swap w.unit (hd.mono hF le_rfl).symm] at hm
  exact (le_div_iff₀' (sq_pos_of_pos hb)).mpr (he.trans hm)

theorem Ladder.paid (l : Ladder P Q R Ω) (w : Vacuum Ω)
    (h : Paid Ω P Q R) (hx : Blend.Prepared R Ω x) (hn : ‖x‖ = 1) :
    Paid x P Q R := by
  obtain ⟨Y,hY,rfl⟩ := hx
  exact ⟨prepared_gap w l.core l.disk l.first (l.beyond.mono (anti l.last)) l.inner
    h.left (anti l.last hY) hn,
    prepared_gap w l.disk l.hull l.last l.beyond l.outer h.right hY hn⟩

theorem Ladder.ready (l : Ladder P Q R Ω) (w : Vacuum Ω)
    (h : Paid Ω P Q R) (hx : Blend.Prepared R Ω x) :
    Ready P Q R x Ω := by
  have ha : Admissible R x Ω := by
    obtain ⟨Y,hY,rfl⟩ := hx
    exact Corner.Approx.prepared w.unit hY
  exact Local.ready l.last w.unit (fun hn =>
    l.paid w h (hx.smul ((‖x‖:ℂ)⁻¹)) (norm_direction hn)) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
