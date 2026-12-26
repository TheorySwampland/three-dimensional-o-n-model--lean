module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Root
import Mathlib.Topology.Order.Monotone

/-! A positive first parameter is attained. Its negative reciprocal
is a zero of the power series, and this zero moves continuously under
locally uniform changes of the series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Filter
open scoped Topology

def position (μ : FieldLaw 2) (A : Source) : ℂ := -(first μ A : ℂ)⁻¹

theorem leading_attained {f : ℂ → ℂ} (hf : Continuous f) (h0 : f 0 ≠ 0)
    (hp : 0 < leading f) : f (Complex.I / Real.sqrt (leading f)) = 0 := by
  have hc : leading f ∈ closure (insert 0 {u : ℝ | 0 < u ∧ f (Complex.I / Real.sqrt u) = 0}) :=
    csSup_mem_closure (Set.insert_nonempty _ _) (leading_bddAbove hf.continuousAt h0)
  have ht : Tendsto (fun u : ℝ => Complex.I / Real.sqrt u) (𝓝 (leading f))
      (𝓝 (Complex.I / Real.sqrt (leading f))) :=
    tendsto_const_nhds.div (Real.continuous_sqrt.tendsto _).ofReal
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp))
  by_contra hn
  have he := ((hf.tendsto _).comp ht).eventually_ne hn
  obtain ⟨u,hu,hpos,hne⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
    ((lt_mem_nhds hp).and he)).exists
  rcases Set.mem_insert_iff.mp hu with rfl | ⟨_,hz⟩
  · exact lt_irrefl _ hpos
  · exact hne hz

theorem at_position {μ : FieldLaw 2} {A : Source} (hm : RegularLaw μ) (ha : Valid A)
    (hp : 0 < first μ A) : series μ A (position μ A) = 0 := by
  have he : (Complex.I / Real.sqrt (first μ A)) ^ 2 = position μ A := by
    rw [position, div_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hp.le,
      neg_div, one_div]
  rw [← he, series_sq hm ha, first_eq_leading]
  exact leading_attained (continuous_generator hm ha) (by simp) hp

theorem position_ne {μ : FieldLaw 2} {A : Source} (hp : 0 < first μ A) :
    position μ A ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'))

theorem first_of_series {ι : Type*} {L : Filter ι} [L.NeBot] {μ : FieldLaw 2} {A : Source}
    {B : ι → Source} (hm : RegularLaw μ) (ha : Valid A) (hb : ∀ᶠ i in L, Valid (B i))
    (ht : TendstoLocallyUniformly (fun i => series μ (B i)) (series μ A) L) :
    Tendsto (fun i => first μ (B i)) L (𝓝 (first μ A)) := by
  have hg : TendstoLocallyUniformly (fun i => generator μ (B i)) (generator μ A) L := by
    have hs := ht.comp (fun t : ℂ => t^2) (continuous_id.pow 2)
    exact (hs.congr_right (series_sq hm ha)).congr_inseparable
      (hb.mono fun _ hi t => Inseparable.of_eq (series_sq hm hi t))
  exact leading_tendsto hg (hb.mono fun _ hi => generator_entire hm hi)
    (generator_entire hm ha) (by simp) (hb.mono fun _ hi => generator_axis hm hi)

theorem position_tendsto {ι : Type*} {L : Filter ι} {μ : FieldLaw 2} {A : Source}
    {B : ι → Source} (ht : Tendsto (fun i => first μ (B i)) L (𝓝 (first μ A)))
    (hp : 0 < first μ A) : Tendsto (fun i => position μ (B i)) L (𝓝 (position μ A)) :=
  (ht.ofReal.inv₀ (Complex.ofReal_ne_zero.mpr hp.ne')).neg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
end
