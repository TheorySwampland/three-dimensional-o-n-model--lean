module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Recursive
public import Mathlib.MeasureTheory.Integral.Pi

/-! Integrate one group of magnetic legs per slot. A scalar test
in each slot suffices when the final joint density is integrable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

namespace Expansion



open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open MeasureTheory
open Network.Flow.Slot (Mass)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {n : ℕ}

theorem rectangles {E : Fin n → Type} [mE : ∀ i, MeasurableSpace (E i)]
    {μ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (Fin n → Mass F u) → ℝ} (hf : Separate f)
    (Y : Fin n → Mass F u) (v : ∀ i, E i → Mass F u)
    (hv : ∀ i, ∀ t : Mass F u → ℝ, Tested t → t (Y i) = ∫ x, t (v i x) ∂μ i)
    {G : (∀ i, E i) → ℝ} (hi : Integrable G (Measure.pi μ))
    (hg : ∀ᵐ x ∂Measure.pi μ, f (fun i => v i (x i)) = G x) :
    f Y = ∫ x, G x ∂Measure.pi μ := by
  induction n with
  | zero =>
    have h₀ : (Measure.pi μ) Set.univ = 1 := by simp
    let _ : IsProbabilityMeasure (Measure.pi μ) := ⟨h₀⟩
    have he := hg.exists
    obtain ⟨x,hx⟩ := he
    rw [integral_unique,measureReal_def,h₀,ENNReal.toReal_one,one_smul,
      Subsingleton.elim (default : ∀ i, E i) x,← hx,Subsingleton.elim Y (fun i => v i (x i))]
  | succ n ih =>
    let _ : ∀ i : Fin n, SigmaFinite (μ i.succ) := fun i => inferInstance
    have hm := (measurePreserving_piFinSuccAbove μ 0).symm
    have ht := hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr hi
    have hp := hm.quasiMeasurePreserving.ae hg
    rw [← hm.integral_comp']
    erw [integral_prod _ ht]
    simp_rw [Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk] at ht hp ⊢
    have htt := ht.prod_right_ae
    have hpp := Measure.ae_ae_of_ae_prod hp
    simp only [Fin.zero_succAbove] at htt hpp ⊢
    have he := hv 0 _ (Initial.Window.fixed_tail hf (Fin.tail Y))
    rw [Fin.cons_self_tail] at he
    rw [he]
    apply integral_congr_ae
    filter_upwards [htt,hpp] with x hx hh
    refine ih (Initial.Window.fixed_head hf (v 0 x)) (Fin.tail Y) (fun i => v i.succ)
      (fun i => hv i.succ) hx ?_
    filter_upwards [hh] with y hy
    refine Eq.trans (congrArg f ?_) hy
    funext i
    cases i using Fin.cases <;> simp
    rfl

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
