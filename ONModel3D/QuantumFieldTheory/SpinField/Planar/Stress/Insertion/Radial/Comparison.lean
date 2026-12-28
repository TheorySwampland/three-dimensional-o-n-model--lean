module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Interior

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! On a backward orbit of degree at most p the dilation form is
bounded above by p. This is an estimate on the whole band, with no
decomposition into individual energies. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

theorem Regular.lt_one (h : Regular t) : t < 1 := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := h.factor
  exact (mul_lt_of_lt_one_right ha.1.1 (hab.trans_le ha.1.2)).trans_le ha.1.2

theorem band_lower (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : x ∈ Band G Δ p) (ht : UnitRadius t) :
    ‖x‖ ≤ t^(-p) * ‖flow G Δ t x‖ := by
  have he := band_estimate hc hb hx ht x
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),sq,mul_assoc] at he
  rcases (norm_nonneg x).eq_or_lt with h | h
  · exact h.symm.trans_le (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))
  exact le_of_mul_le_mul_left he h

theorem band_compare (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : x ∈ Band G Δ p) {w : ℝ} (hw : 0 < w)
    (hs : UnitRadius (Real.exp w * t)) :
    ‖flow G Δ (Real.exp w * t) x‖^2 ≤ Real.exp ((2*p)*w) * ‖flow G Δ t x‖^2 := by
  have hr : UnitRadius (Real.exp (-w)) :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)⟩
  have he := band_lower hc hb (band_invariant hc hb hs p _ hx) hr

  rw [flow_mul hc hb hr hs,← mul_assoc,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,neg_mul_neg] at he
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq ?_
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  ring_nf

private theorem compression_chord_raw (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hu : Transverse G Δ) (ht : Regular t)
    (i : Fin 3) {w : ℝ} (hw : 0 < w) (hs : UnitRadius (Real.exp w * t)) (f : Raw) :
    w * (‖raised G Δ ht.radius i (lift G Δ f)‖^2 - ‖lowered G Δ ht.radius i (lift G Δ f)‖^2) ≤
      ‖flow G Δ (Real.exp w * t) (lift G Δ f)‖^2 - ‖flow G Δ t (lift G Δ f)‖^2 := by
  have hm : M₀ G Δ i i (shrink Δ ht.radius f) = 0 := by
    have he (x : Word) : Word.M G Δ i i x = 0 := by
      have hz : Radial.angular x.point i i = 0 := by funext k; simp [Radial.angular]
      rw [Word.M,M,hz,map_zero]
    simp only [M₀,lin_combine,combine,he,smul_zero,Finset.sum_const_zero]

  rw [raised_lift hc hb hu ht,lowered_lift hc hb hu ht,flow_lift hc hb hs,flow_lift hc hb ht.radius,
    ← real_inner_self_eq_norm_sq,gram₀ hc,hm,inner_zero_right,ite_eq_left rfl,lift_shrink,
    real_inner_self_eq_norm_sq,D₀]
  linarith only [energy_chord hc ht.radius hw hs f]

theorem compression_chord (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hu : Transverse G Δ) (ht : Regular t)
    (i : Fin 3) {w : ℝ} (hw : 0 < w) (hs : UnitRadius (Real.exp w * t)) (x : Space G Δ) :
    w * (‖raised G Δ ht.radius i x‖^2 - ‖lowered G Δ ht.radius i x‖^2) ≤
      ‖flow G Δ (Real.exp w * t) x‖^2 - ‖flow G Δ t x‖^2 :=
  (dense_lift G Δ).induction_on
    (p := fun z => w * (‖raised G Δ ht.radius i z‖^2 - ‖lowered G Δ ht.radius i z‖^2) ≤
      ‖flow G Δ (Real.exp w * t) z‖^2 - ‖flow G Δ t z‖^2)
    x (isClosed_le (by fun_prop) (by fun_prop)) (compression_chord_raw hc hb hu ht i hw hs)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
