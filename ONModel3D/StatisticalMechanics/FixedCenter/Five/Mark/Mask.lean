module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Exception
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Recovery

/-! The exceptional set is a function of the interpolated position: one reads
both endpoints there and tests the displacement and endpoint ratio site by site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Mark

open MeasureTheory Transport

variable {V : Type} [Fintype V] {s : ℝ} {c : ℝ → ℝ} {g : (V → ℝ) → V → ℝ}
  {π : Measure ((V → ℝ) × (V → ℝ))} {B : (V → ℝ) → Finset V}
local notation "X" => (V → ℝ)
local notation "P" => ((V → ℝ) × (V → ℝ))

/-- Exceptional sites recovered from one position and its velocity. -/
def mask (hc : Smooth c) (h s : ℝ) (g : X → X) (w : X) : Finset V :=
  Amplify.bad h (hc.recover s g w, hc.recover (s - 1) g w)

omit [Fintype V] in
theorem measurable_recover (hc : Smooth c) (s : ℝ) (hm : Measurable g) :
    Measurable (hc.recover s g) := by
  have hu : Measurable (fun w i => hc.inv (g w i)) :=
    measurable_pi_iff.mpr fun i => hc.measurable_inv.comp ((measurable_pi_apply i).comp hm)
  exact measurable_id.add (hu.const_smul s)

theorem measurable_mask (hc : Smooth c) (h s : ℝ) (hm : Measurable g) :
    Measurable (mask hc h s g) :=
  (Amplify.measurable_bad h).comp
    ((measurable_recover hc s hm).prodMk (measurable_recover hc (s - 1) hm))

theorem mask_point (hc : Smooth c) (h : ℝ) (hg : ExtendsSpeed π c s g)
    {z : P} (hz : z ∈ π.support) : mask hc h s g (point s z) = Amplify.bad h z := by
  rw [mask, hg.recover_fst hc hz, hg.recover_snd hc hz]

theorem ae_mask (hc : Smooth c) (h : ℝ) (hg : ExtendsSpeed π c s g) :
    ∀ᵐ z ∂π, mask hc h s g (point s z) = Amplify.bad h z := by
  filter_upwards [Measure.support_mem_ae] with z hz
  exact mask_point hc h hg hz

theorem map_mask (hc : Smooth c) (h : ℝ) (hg : ExtendsSpeed π c s g) :
    (π.map (point s)).map (mask hc h s g) = π.map (Amplify.bad h) := by
  rw [Measure.map_map (measurable_mask hc h s hg.lipschitz.choose_spec.continuous.measurable)
    (continuous_point s).measurable]
  exact Measure.map_congr (ae_mask hc h hg)

theorem measurable_card (hB : Measurable B) : Measurable (fun w => ((B w).card : ℝ)) :=
  (measurable_of_countable (fun A : Finset V => (A.card : ℝ))).comp hB

theorem integral_card (hc : Smooth c) (h : ℝ) (hg : ExtendsSpeed π c s g) :
    (∫ w, ((mask hc h s g w).card : ℝ) ∂π.map (point s)) =
      ∫ z, ((Amplify.bad h z).card : ℝ) ∂π := by
  have hm := measurable_mask hc h s hg.lipschitz.choose_spec.continuous.measurable
  rw [integral_map (continuous_point s).measurable.aemeasurable
    (measurable_card hm).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_mask hc h hg] with z hz
  rw [hz]

variable {E : Type} [Fintype E] [DecidableEq V] {u v : E → V} {J : E → ℝ} {D : ℝ}

theorem integral_price (hn : Network u v J D) (y : E → ℝ) (d : X) (L : ℝ)
    (π : Measure P) (s : ℝ) :
    (∫ w, Amplify.price u v J y d L w ∂π.map (point s)) =
      ∫ z, Amplify.price u v J y d L (point s z) ∂π :=
  integral_map (continuous_point s).measurable.aemeasurable
    (Amplify.continuous_price hn y d L).aestronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Mark
end
