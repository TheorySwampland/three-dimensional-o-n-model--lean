module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Continuation
public import UniqueCFT.Analysis.Modular.Logarithm.Strip
import UniqueCFT.Analysis.Modular.Borchers.Amplitude
import Mathlib.Tactic.Linarith

/-! Continue the symmetric interval identity from real translations to time i.
A movable Gaussian test vector absorbs the dilation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter

open UniqueCFT.Modular
open Complex Filter Set
open scoped Topology InnerProductSpace Real

open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Modular.Logarithm (power power_real power_analytic)

private theorem maps_strip {z : ℂ} (hz : 0 ≤ z.im) : boostTime z ∈ Borchers.strip := by
  change 0 ≤ (boostTime z).im ∧ (boostTime z).im ≤ π
  rw [boostTime,log_im]
  refine ⟨arg_nonneg_iff.mpr ?_,arg_le_pi _⟩
  rw [div_im,add_im,add_re,sub_im,sub_re,one_re,one_im,← sub_div]
  exact div_nonneg (by nlinarith) (normSq_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : StandardSubspace E} {A B : TubeAxis E} {x y : E}

private theorem pairing_shift (S : StandardSubspace E) (b : ℝ) (u v : E) :
    Borchers.pairing S (Borchers.orbit S b u) v =
      Borchers.pairing S (zeroOperator S u) (motion S (-b) v) := by
  rw [Borchers.orbit_base]
  change ⟪polar S _,_⟫_ℂ = ⟪polar S _,_⟫_ℂ
  rw [polar_motion,← (motion S b).inner_map_map (polar S (zeroOperator S u)) (motion S (-b) v),
    ← motion_add,add_neg_cancel,motion_zero]

theorem transfer (hx : Graph D x y) (he : ∀ r ∈ Ioo (-1:ℝ) 1,
    motion S (-Real.log (1-r^2)) (B.act r x) =
      A.act r (motion D (Real.log ((1+r)/(1-r))) x)) :
    B.act I x = motion S (Real.log 2) (A.act I (power D x mid)) := by
  apply (motion S (-Real.log 2)).injective
  rw [← motion_add,neg_add_cancel,motion_zero]
  refine Borchers.test_ext S fun u _ => ?_
  let f (z : ℂ) := Borchers.pairing S (Borchers.orbit S (boostScale z) u) (B.act z x)
  let g (z : ℂ) := Borchers.pairing S (zeroOperator S u) (A.act z (power D x (boostTime z)))
  have ho := Borchers.orbit_differentiable S u
  have ha := power_analytic hx
  have hi : f I = g I := by
    refine unique (f := f) (g := g) ?_ ?_ (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · exact ((Borchers.pairing S).differentiable.comp_differentiableOn
        (ho.comp_differentiableOn scale_hol)).clm_apply (B.upper x).hol
    · refine (Borchers.pairing S _).differentiable.comp_differentiableOn ?_
      exact moving_differentiable (V := A.act) (isOpen_lt continuous_const continuous_im)
        (fun z hz v => A.contract hz.le v) (fun v => (A.upper v).hol)
        (ha.1.comp time_hol fun _ hz => time_mem hz)
    · exact ((Borchers.pairing S).continuous.continuousAt.comp
        (ho.continuous.continuousAt.comp (at_real ht).2.2.2)).continuousWithinAt.clm_apply
        ((B.upper x).cont _ (by simp : (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im}))
    · have hm : (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
      refine (Borchers.pairing S _).continuous.continuousAt.comp_continuousWithinAt ?_
      refine moving_continuous (V := A.act) (f := fun z => power D x (boostTime z))
        (fun z hz v => A.contract hz v) ((A.upper _).cont _ hm) ?_
      exact (ha.2 _ (maps_strip hm)).comp (at_real ht).2.2.1.continuousWithinAt
        (fun _ hz => maps_strip hz)
    · unfold f g
      rw [(at_real ht).1,(at_real ht).2.1,power_real hx,pairing_shift,he _ ht]
  unfold f g at hi
  rw [at_I.1,at_I.2,pairing_shift] at hi
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter
end
