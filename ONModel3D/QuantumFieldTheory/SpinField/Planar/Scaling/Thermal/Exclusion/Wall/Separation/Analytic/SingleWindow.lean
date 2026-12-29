module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.StencilLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Individual

/-! Any sufficiently small cutoff around a moving letter is an
isolated translation test. The radius may be selected after fixing
the finite word. Stationary letters require no shell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

variable {ι : Type*} {l : Filter ι} {Z : Experiment ι} {s : Marks}
    {p d : ℕ} {t R A B C r : ℝ} {f : Point 2 → ℝ}

theorem Window.not_origin (h : Window R f) (j : Fin 3) :
    (0 : Point 2) ∉ tsupport (coeff f j) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [h.inside.eventuallyEq_nhds] with y hy
  rw [coeff,hy.fderiv_eq,fderiv_const_apply]
  rfl

theorem Fits.active_center (h : Z.Fits l p d A B C)
    (hi : Within shell s) (ht : Z.RegularTime t)
    {k : Fin (s.length+2)} (hk : rate s k ≠ 0) :
    dist (Z.site s t k) Z.origin ≤ 76*Z.unit := by
  cases k using Fin.cases with
  | zero => exact near_origin h.positive ht.1 _ (y := 0) (by simp)
  | succ k =>
    cases k using Fin.cases with
    | zero => exact (hk rfl).elim
    | succ k =>
      simp only [site,Parallel.join,Fin.cons_succ]
      exact near_origin h.positive ht.1 _ (hi _ (label s k).property).2.le

theorem Fits.slot_gap [l.NeBot] (h : Z.Fits l p d A B C)
    (hr : 0 < r)
    (hc : ∀ᶠ i in l, Walk.Clear (Z.N i) r (Z.W i) (Z.centers s t i))
    {k j : Fin (s.length+2)} (hne : k ≠ j) :
    r ≤ dist (Z.site s t k) (Z.site s t j) := by
  by_contra! he
  obtain ⟨i,h₁,h₂,h₃⟩ := (hc.and ((near_box h.grows (h.placed s t k)
    (h.placed s t j) he).and (h.grows.eventually (eventually_gt_atTop 0)))).exists
  have hv := Critical.mem_box_norm.mp h₂
  rw [← dist_eq_norm] at hv
  have hp : 0 < r * Z.N i := by positivity
  linarith only [hp,hv,Nat.floor_le hp.le,h₁.far hne]

theorem Window.isolates {k : Fin (s.length+2)} (h : Window R f)
    (hu : 0 < Z.unit) (hR : R ≤ Z.unit)
    (hc : dist (Z.site s t k) Z.origin ≤ 76*Z.unit)
    (hd : ∀ j, k ≠ j → R < dist (Z.site s t k) (Z.site s t j)) :
    Z.active s t k f ∧ Z.Flat s t (impulse s k) (actuate f (Z.site s t k) (rate s k)) := by
  have far (x : Point 2) (hx : R < dist x (Z.site s t k)) :
      f (x-Z.site s t k) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro he
    exact hx.not_ge (by rw [dist_eq_norm]; exact h.support _ he)
  constructor
  · intro j y hy
    have hn := h.radius _ hy
    have hm : dist (Z.site s t k + y) (Z.site s t k) = ‖y‖ := by
      rw [dist_eq_norm,add_sub_cancel_left]
    constructor
    · rw [Metric.mem_ball]
      linarith only [hu,hR,hc,hn,hm,
        dist_triangle (Z.site s t k + y) (Z.site s t k) Z.origin]
    rintro ⟨b,hb⟩
    by_cases he : k = b
    · subst b
      have hz : y = 0 := by
        exact add_left_cancel (hb.symm.trans (add_zero _).symm)
      exact h.not_origin _ (hz ▸ hy)
    exact (hd b he).not_ge (by rw [hb,dist_comm,hm]; exact hn)
  refine ⟨contDiff_const.mul (h.smooth.comp (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro x hx
    have hg : R < dist x (Z.site s t k) := by
      linarith only [hu,hR,hc,hx,dist_triangle x (Z.site s t k) Z.origin]
    rw [actuate,far _ hg,mul_zero]
  intro j
  by_cases he : k = j
  · subst j
    have hv : Tendsto (fun x => x-Z.site s t k) (𝓝 (Z.site s t k)) (𝓝 0) :=
      by simpa only [sub_self,id_eq] using
        (show Tendsto id (𝓝 (Z.site s t k)) (𝓝 (Z.site s t k)) from tendsto_id).sub_const (Z.site s t k)
    filter_upwards [hv.eventually h.inside] with x hx
    rw [actuate,hx,mul_one,impulse,ite_eq_left rfl]
  have hh := hd j he
  rw [dist_comm] at hh
  filter_upwards [((continuous_id.dist (continuous_const (y := Z.site s t k))).tendsto
    (Z.site s t j)).eventually_const_lt hh] with x hx
  rw [actuate,far x hx,mul_zero,impulse,ite_eq_right he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
