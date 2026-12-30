module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Excise
import Mathlib.Tactic.Positivity

/-! Replacing the root letter extends from finite words to the Hilbert
space. The lower bound on a letter gives a uniform inverse estimate for
the restriction of an exterior vector to its root cylinder. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive)
open LocalTest (condition condition_expand cut cut_ae cut_le)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ : ℝ}

/-- Insert a at the root, keeping all the remaining letters of the word. -/
@[expose] def restore (a : A) (S : Finset Site) (w : ↥(S.erase 0) → A) (u : ↥S) : A :=
  if h : u.val = 0 then a else w ⟨u.val,mem_erase.mpr ⟨h,u.property⟩⟩

private theorem slice_expand (p : Letters A) (a : A) (S : Finset Site) (f : (↥S → A) → ℝ) :
    slice p a ((Hilbert.tests p).expand (S.erase 0) (f ∘ restore a S)) =
      slice p a ((Hilbert.tests p).expand S f) := by
  let x : ↥({0} : Finset Site) → A := fun _ => a
  change cut {0} x _ = cut {0} x _
  refine Lp.ext ?_
  filter_upwards [cut_ae {0} x ((Hilbert.tests p).expand (S.erase 0) (f ∘ restore a S)),
    cut_ae {0} x ((Hilbert.tests p).expand S f),
    Meet.Terminal.evaluate_word p (S.erase 0) (f ∘ restore a S),
    Meet.Terminal.evaluate_word p S f] with z hx hy hu hv
  rw [hx,hy,hu,hv]
  split
  · rename_i he
    refine congrArg f (funext fun u => ?_)
    unfold restore
    split
    · rename_i hi
      exact (congrFun he ⟨0,mem_singleton_self _⟩).symm.trans (congrArg z hi.symm)
    rfl
  rfl

private theorem floor_norm (hκ : 0 < κ) (hp : Lower p κ) (a : A)
    {F : Hilbert p} (hf : condition p 0 F = F) :
    Real.sqrt κ * ‖F‖ ≤ ‖slice p a F‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt hκ.le]
  exact Carrier.fixed_floor hκ hp (fun _ => a) hf

theorem replace_spec (hκ : 0 < κ) (hp : Lower p κ) (a : A) (F : Hilbert p) :
    condition p 0 (replace a F) = replace a F ∧ slice p a (replace a F) = slice p a F := by
  let Q := Hilbert.sample p (positive hp hκ)
  let V (n : ℕ) := Q.localize (box n) F
  let W (n : ℕ) := (Hilbert.tests p).expand ((box n).erase 0)
    (fun w => Q.average (box n) (restore a (box n) w) F)
  have hV : Tendsto V atTop (𝓝 F) := full_localize (positive hp hκ) F
  have he (n) : slice p a (W n) = slice p a (V n) := by
    unfold V
    rw [Q.localize_apply]
    exact slice_expand p a (box n) (fun w => Q.average (box n) w F)
  have hw (n) : condition p 0 (W n) = W n := condition_expand (notMem_erase _ _) _
  have hc : CauchySeq W := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hs := Real.sqrt_pos.mpr hκ
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hV.cauchySeq (Real.sqrt κ * ε) (mul_pos hs hε)
    refine ⟨N,fun m hm n hn => (mul_lt_mul_iff_right₀ hs).mp ?_⟩
    rw [dist_eq_norm]
    refine (floor_norm hκ hp a (F := W m - W n) (by rw [map_sub,hw,hw])).trans_lt ?_
    rw [map_sub,he,he,← map_sub]
    have h := hN m hm n hn
    rw [dist_eq_norm] at h
    exact (cut_le {0} (fun _ => a) (V m - V n)).trans_lt h
  obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete hc
  have hex : ∃ G : Hilbert p, condition p 0 G = G ∧ slice p a G = slice p a F :=
    ⟨G,tendsto_nhds_unique (((condition p 0).continuous.tendsto _).comp hG)
      (hG.congr fun n => (hw n).symm),
      tendsto_nhds_unique (((slice p a).continuous.tendsto _).comp hG)
        ((((slice p a).continuous.tendsto _).comp hV).congr fun n => (he n).symm)⟩
  rw [replace,dite_eq_left hex]
  exact hex.choose_spec

theorem replace_eq (hκ : 0 < κ) (hp : Lower p κ) (a : A) {F G : Hilbert p}
    (hg : condition p 0 G = G) (he : slice p a G = slice p a F) : replace a F = G := by
  obtain ⟨h₁,h₂⟩ := replace_spec hκ hp a F
  have hb := floor_norm hκ hp a (F := replace a F - G) (by rw [map_sub,h₁,hg])
  rw [map_sub,h₂,he,sub_self,norm_zero] at hb
  by_contra h
  exact (mul_pos (Real.sqrt_pos.mpr hκ) (norm_pos_iff.mpr (sub_ne_zero.mpr h))).not_ge hb

theorem replace_expand (hκ : 0 < κ) (hp : Lower p κ) (a : A) (S : Finset Site)
    (f : (↥S → A) → ℝ) :
    replace a ((Hilbert.tests p).expand S f) = (Hilbert.tests p).expand (S.erase 0) (f ∘ restore a S) :=
  replace_eq hκ hp a (condition_expand (notMem_erase _ _) _) (slice_expand p a S f)

theorem replace_bound (hκ : 0 < κ) (hp : Lower p κ) (a : A) (F : Hilbert p) :
    Real.sqrt κ * ‖replace a F‖ ≤ ‖F‖ := by
  obtain ⟨h₁,h₂⟩ := replace_spec hκ hp a F
  refine (floor_norm hκ hp a h₁).trans ?_
  rw [h₂]
  exact cut_le {0} (fun _ => a) F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe
end
