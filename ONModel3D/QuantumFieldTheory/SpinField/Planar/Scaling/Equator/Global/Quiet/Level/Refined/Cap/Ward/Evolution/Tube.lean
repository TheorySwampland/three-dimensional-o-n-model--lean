module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Relation
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Holomorphic equality on a vertical germ determines the reading
at every time of the common open interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Complex Filter Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ε a : ℝ} {F G : ℂ → ℂ}

def tube (ε : ℝ) := {z : ℂ | z.re ∈ Compare.interval ∧ z.im ∈ Ioo (-ε) ε}

theorem opened (ε : ℝ) : IsOpen (tube ε) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

theorem connected (ε : ℝ) : IsPreconnected (tube ε) :=
  (((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)).inter
    ((convex_halfSpace_im_gt (-ε)).inter (convex_halfSpace_im_lt ε))).isPreconnected

theorem small (h : a ≤ ε) : tube a ⊆ tube ε :=
  fun _ hz => ⟨hz.1,lt_of_le_of_lt (neg_le_neg h) hz.2.1,hz.2.2.trans_le h⟩

theorem axis (hε : 0 < ε) {t : ℝ} (ht : t ∈ Compare.interval) : (t:ℂ) ∈ tube ε :=
  ⟨ht,neg_lt_zero.mpr hε,hε⟩

theorem opposite {t : ℝ} (ht : t ∈ Compare.interval) : -t ∈ Compare.interval :=
  ⟨neg_lt_neg ht.2,neg_lt.mp ht.1⟩

theorem uniqueness (hε : 0 < ε)
    (hF : DifferentiableOn ℂ F (tube ε)) (hG : DifferentiableOn ℂ G (tube ε))
    (he : ∀ᶠ u : ℝ in 𝓝 0, F (u*I) = G (u*I)) :
    EqOn F G (tube ε) := by
  refine (hF.analyticOnNhd (opened ε)).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd (opened ε)) (connected ε) (axis hε Compare.zero_mem) ?_
  have ht : Tendsto (fun s : ℝ => (s:ℂ)*I) (𝓝[≠] 0) (𝓝[≠] ((0:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc := ((continuous_ofReal.mul_const I).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
      simpa using hc
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun e => hs (ofReal_injective ((mul_eq_zero.mp (e.trans ofReal_zero)).resolve_right
      I_ne_zero |>.trans ofReal_zero.symm))
  exact ht.frequently (eventually_nhdsWithin_of_eventually_nhds he).frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
