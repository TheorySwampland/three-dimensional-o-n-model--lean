module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Step
import Mathlib.Tactic.Positivity

/-! Compare two choices of outer predictions to the single long transfer of their inner predictions, all against the same original measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace

open Finset WordJet TreeJet
open scoped Classical
attribute [local instance] Ring.finite

variable {A : Type} [Fintype A] {S : Finset Site}
    {Q : Model (↥S → A)} {Y T : Ring A S}
    {k n : ℕ} {r δ η χ ω M K H B : ℝ}
    {X Z : Fin 2 → (↥S → A) → Direction}
    {f g : Fin 2 → Y.Out → Direction} {f' g' : Fin 2 → T.Out → Direction}

open Wedge (area previous)

theorem Segment.compare (h : Segment Q k r δ η Y T χ ω M)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ η) (hn : n ≤ k)
    (hf : Trial Q k r η Y X f K) (hg : Trial Q k r η Y Z g K)
    (hf' : Forecast Q k r η T X f' K) (hg' : Forecast Q k r η T Z g' K)
    (i : Fin 2) :
    area Q T.kernel n r (f' i) (g' i) ≤
      area Q T.kernel n r (next Q k r δ Y T f i) (next Q k r δ Y T g i) +
        128*((k:ℝ)+1)*η*K^2 := by
  have ha := h.advance hd hu he hf
  have hb := h.advance hd hu he hg
  exact Wedge.cross (hf'.own i) (ha.own i) (hg'.own i) (hb.own i)
    h.stable (hf.tested i).link.left.nonneg (hf'.tested i).bound (hg'.tested i).bound
      (ha.tested i).bound (hb.tested i).bound hn

omit [Fintype A] in
theorem mass_mono (hn : n ≤ k) (Y : Ring A S) (r : ℝ) (f : Y.Out → Direction) :
    Y.charge.mass n r f ≤ Y.charge.mass k r f :=
  Y.charge.mean_mono fun _ => Wedge.mono hn r _

theorem Segment.recurrence (h : Segment Q k r δ η Y T χ ω M)
    (hr : 0 < r) (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ η)
    (hχ : 0 ≤ χ) (hM : 0 ≤ M) (hn : n ≤ k)
    (hf : Trial Q k r η Y X f K) (hg : Trial Q k r η Y Z g K)
    (hf' : Forecast Q k r η T X f' K) (hg' : Forecast Q k r η T Z g' K)
    (hF : ∀ i, Y.charge.mass k r (f i) ≤ B) (hG : ∀ i, Y.charge.mass k r (g i) ≤ B)
    (i : Fin 2) :
    let E := (n+1:ℝ)*(ω*B)
    let L := χ*(M*B)
    area Q T.kernel n r (f' i) (g' i) ≤
      2*(E*L+(L+E)*E) + 10*previous Q Y.kernel n r (f i) (g i) +
        128*((k:ℝ)+1)*η*K^2 := by
  obtain ⟨H,hH⟩ := h.leading
  have hF' := fun i => (mass_mono hn Y r (f i)).trans (hF i)
  have hG' := fun i => (mass_mono hn Y r (g i)).trans (hG i)
  have hB := (Y.charge.mass_pos ..).trans (hF i)
  refine (h.compare hd hu he hn hf hg hf' hg' i).trans (add_le_add ?_ le_rfl)
  exact step hχ h.odd hH h.pass.positive hr hd hu hn hf.colors hg.colors hB hF' hG' i
    ((h.first (f i) n).trans (mul_le_mul_of_nonneg_left (hF' i) hM))
    ((h.first (g i) n).trans (mul_le_mul_of_nonneg_left (hG' i) hM))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace
end
