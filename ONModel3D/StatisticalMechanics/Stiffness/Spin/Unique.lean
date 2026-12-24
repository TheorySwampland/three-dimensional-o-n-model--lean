module

public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Fourier

/-! A lattice kernel with a given displacement has at most one symbol on the
open period cube away from the zero momentum. Its Fourier coefficients
determine the symbol almost everywhere, and continuity removes the
exceptional set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory Set UnitAddTorus Spin
open QuantumFieldTheory.SpinField.Critical

private theorem phase_split (d k : Momentum) (x : Site) :
    Complex.exp (Complex.I * (∑ i, k i * ((x i : ℝ) + d i) : ℝ)) =
      Complex.exp (Complex.I * (∑ i, k i * d i : ℝ)) * mFourier x (toFrequency k) := by
  rw [← wave_eq,← Complex.exp_add]
  congr 1
  push_cast
  simp only [mul_add,Finset.sum_add_distrib]
  ring

theorem HasSymbol.ae_eq {K : Site → ℝ} {d : Momentum} {F G : Momentum → ℂ}
    (hF : HasSymbol K d F) (hG : HasSymbol K d G) : F =ᵐ[volume.restrict zone] G := by
  let e (k : Momentum) := Complex.exp (Complex.I * (∑ i, k i * d i : ℝ))
  have he : Continuous e := by unfold e; fun_prop
  have hn (k : Momentum) : ‖e k‖ = 1 := by
    simp only [e,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I]
  have hb {H : Momentum → ℂ} (hH : IntegrableOn H zone volume) :
      IntegrableOn (fun k => H k * e k) zone volume :=
    Integrable.mul_bdd (c := 1) hH he.aestronglyMeasurable (.of_forall fun k => (hn k).le)
  have hm {H : Momentum → ℂ} (hH : IntegrableOn H zone volume) (x : Site) :
      IntegrableOn (fun k => H k * e k * mFourier x (toFrequency k)) zone volume :=
    (hb hH).mul_bdd (c := 1)
      ((mFourier x).continuous.comp continuous_toFrequency).aestronglyMeasurable
      (.of_forall fun _ => (norm_mode x _).le)
  have hz := ae_zero_of_modes (g := fun k => F k * e k - G k * e k) ((hb hF.1).sub (hb hG.1))
    fun x => by
      have h := (hF.2.2 x).symm.trans (hG.2.2 x)
      have hp : (2 * (Real.pi : ℂ)) ^ 3 ≠ 0 := by simp [Real.pi_ne_zero]
      rw [div_left_inj₀ hp,← sub_eq_zero] at h
      simp only [sub_mul]
      rw [integral_sub (hm hF.1 x) (hm hG.1 x),← h]
      congr 1 <;> refine integral_congr_ae (.of_forall fun k => ?_) <;>
        simp only [phase_split,e] <;> ring
  filter_upwards [hz] with k hk
  have h : (F k - G k) * e k = 0 := by rw [sub_mul]; exact hk
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _))

/-- The symbol is unique at every nonzero momentum of the open cube. -/
theorem HasSymbol.eqOn {K : Site → ℝ} {d : Momentum} {F G : Momentum → ℂ}
    (hF : HasSymbol K d F) (hG : HasSymbol K d G) : EqOn F G (interior zone \ {0}) :=
  Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset (sdiff_subset.trans interior_subset) (hF.ae_eq hG))
    (isOpen_interior.sdiff isClosed_singleton) hF.2.1 hG.2.1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
