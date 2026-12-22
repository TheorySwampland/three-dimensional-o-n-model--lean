module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip.Height

/-! Estimate the joint holomorphic limit at both signs of a prescribed height inside the narrower strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip

open Filter Set Metric NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularVerticalStrip)
open Critical.Rotation (window pane)
open scoped Topology
variable {p : ℝ → ℂ} {w b D s : ℝ} {F : ℕ → ℂ → ℂ}

open Complex

theorem Steps.at_height {freq : ℝ} (h : Steps p w b freq D F)
    (hw : 0 < w) (hb : 0 < b) {s sign : ℝ}
    (hf : 0 < freq) (he : freq * (w/2) = Real.pi/2)
    (hs : |s| < w/2) (hsig : |sign| = 1)
    {G : ℂ → ℂ} (hlim : TendstoLocallyUniformlyOn F G atTop (window w b)) :
    ‖G ((s : ℂ) + ((sign*b : ℝ) : ℂ)*I)‖ ≤
      D * (1 + 20*(1+0)) := by
  let line (z : ℂ) := (s : ℂ) + (sign : ℂ)*z
  have hline : Differentiable ℂ line :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hmap : MapsTo line (closure (angularRectangle (w/2) (b+1))) (pane w b) := by
    have hsub : closure (angularRectangle (w/2) (b+1)) ⊆
        {z | z.re ∈ Icc (-(w/2)) (w/2) ∧ z.im ∈ Icc 0 (b+1)} :=
      closure_minimal (fun _ hz => ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩)
        ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im))
    intro z hz
    obtain ⟨hr,hi⟩ := hsub hz
    simp [pane,line,abs_mul,hsig,abs_of_nonneg hi.1,hi.2]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,hsig,one_mul]
    linarith [abs_le.mpr hr]
  have hpt : line (b*I) ∈ window w b := by
    simp [line,window,abs_mul,hsig,abs_of_pos hb]
    linarith
  rw [ofReal_mul, mul_assoc]
  apply telescope (half_pos hw) hf he hb h.nonneg
    (fun j z => F j (line z)) (hlim.tendsto_at hpt) (h.initial _ (window.subset w b hpt))
  · intro j
    apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (((h.diff (j+1) _ (hmap hz)).comp z (hline z)).sub
      ((h.diff j _ (hmap hz)).comp z (hline z))).differentiableWithinAt
  · exact fun j z hz => h.step j _ (hmap (frontier_subset_closure hz))
  · intro j z hz him
    have hzr : ((line z).re : ℂ) = line z := by
      apply Complex.ext
      · rfl
      · simp [line,him]
    simpa only [hzr] using h.edge j (line z).re (hmap (frontier_subset_closure hz)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip
end
