module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Transport.Adjust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The comparison of consecutive aperture bands is made before
the row limit, on a fixed compact time interval. Its summable cost
gives a common ceiling on all sufficiently narrow bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter Set Real MeasureTheory
open Equator.Loop.Time (potential)
open Equator.Loop.Time.Drift (span span_mem late_aperture)
open Equator.Window (Direction aperture table aperture_succ band_step)
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology

variable {b : ℕ → Length.Band} {t e : ℕ → ℝ} {α p z : ℝ}

def values (b : ℕ → Length.Band) (t : ℕ → ℝ) (α p z : ℝ) (i k : ℕ) (s : ℝ) : ℝ :=
  table (potential (entropy (b i)) α p) z k (t i+s)

theorem Adjusted.bounded (h : Adjusted b t α p z e) (a : Drift.Input)
    (ha : 0 < α) (hp : 0 < p) (hz : exp z ≤ 1/32) (he : Summable e)
    (hb : Reheat.FixedAperture (values b t α p z)) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ s : ℝ, ∀ᶠ i in atTop, |values b t α p z i k s| ≤ B := by
  let D : ℝ := 2048
  refine Reheat.fixed_ceiling (D := D) hb (he.mul_left D) ?_
  filter_upwards [h] with k hk s
  filter_upwards [hk s (s+D)] with i hi
  let F := potential (entropy (b i)) α p
  have hrect (r : ℝ) (hr : r ∈ Icc (t i+s) (t i+s+D))
      (y : ℝ) (hy : y ∈ Icc (aperture z k - 16) (aperture z k)) :
      Direction F (1/128) (e k) r y := by
    have h₀ := hi (r-t i) ⟨by linarith only [hr.1],by linarith only [hr.2]⟩ y hy.2
    rw [add_comm (t i),sub_add_cancel] at h₀
    have he' := late_aperture hz hy.2
    apply Drift.potential_direction a (b i) ha hp he'
    linarith only [h₀,Drift.reading_nonneg a (b i) ha hp he'.le k r]
  simpa only [values,table,aperture_succ,add_assoc,F] using
    band_step hrect (show 0 ≤ D by norm_num [D]) (by norm_num [D])

theorem Adjusted.budget (h : Adjusted b t α p z e) (a : Drift.Input)
    (ha : 0 < α) (hp : 0 < p) (hz : exp z ≤ 1/32) (he : Summable e)
    (hb : Reheat.FixedAperture (values b t α p z)) :
    Budget b t α (π/4) (values b t α p z) e := by
  refine ⟨ha,by positivity,he.tendsto_atTop_zero,h.bounded a ha hp hz he hb,?_⟩
  filter_upwards [h] with k hk l r
  filter_upwards [hk l r] with i hi x hx
  have hx' : exp (aperture z k) < 1/16 := late_aperture hz le_rfl
  let F := potential (entropy (b i)) α p
  let y := aperture z k
  have hh := Drift.potential_rates a (b i) ha hp hx' (t i+x)
  have hd : HasDerivAt (F ∘ fun v => (v,y))
      (fderiv ℝ F (t i+x,y) (1,0)) (t i+x) :=
    hh.diff.hasFDerivAt.comp_hasDerivAt (l := F)
      (f := fun v => (v,y)) (t i+x)
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hshift : HasDerivAt (fun v => t i + v) 1 x := (hasDerivAt_id' x).const_add _
  have hd' : HasDerivAt (values b t α p z i k)
      (fderiv ℝ F (t i+x,y) (1,0)) x := by
    simpa only [one_smul] using! hd.scomp x hshift
  unfold F y at hd'
  rw [hh.speed] at hd'
  have h₀ := smooth_nonneg ha (Drift.profile_order a (b i) hp hx'.le) (t i+x)
  have h₁ := hi x hx _ le_rfl
  have h₂ := Drift.reading_nonneg a (b i) ha hp hx'.le k (t i+x)
  have h₃ := Drift.gap_le a (b i) ha hp hx'.le k (t i+x)
  exact ⟨gap_weighted a _ ha (span_mem k).1 _,_,hd',by linarith only [h₀,h₁,h₂],
    by linarith only [h₀,h₁,h₃]⟩

def Anchored (α : ℝ) : Prop :=
  ∃ p₀ > (0:ℝ), ∀ p ∈ Ioc (0:ℝ) p₀, ∀ᶠ x in atBot, ∃ A : ℝ,
    ∀ᶠ u in atTop, ∀ β : Length.Band, |potential (entropy β) α p (u,x)| ≤ A

theorem Prices.windows (h : Prices b t) (a : Drift.Input) (ht : Tendsto t atTop atTop)
    (ha : α ∈ Ioo (0:ℝ) (1/64)) (hf : Anchored α) : Windows b t := by
  obtain ⟨p₀,hp₀,had⟩ := h.adjust a ha
  obtain ⟨q₀,hq₀,hf⟩ := hf
  let p := min p₀ q₀
  have hp := lt_min hp₀.1 hq₀
  let z := log (1/32)
  have hz : exp z ≤ 1/32 := (exp_log (by norm_num : (0:ℝ) < 1/32)).le
  obtain ⟨e,he,hd⟩ := had p ⟨hp,min_le_left ..⟩ z
    (exp_le_one_iff.mp (hz.trans (by norm_num)))
  have hb : Reheat.FixedAperture (values b t α p z) := by
    apply Filter.Eventually.frequently
    filter_upwards [(Equator.Loop.Time.Fixed.aperture_limit z).eventually
      (hf p ⟨hp,min_le_right ..⟩)] with k hk
    obtain ⟨A,hA⟩ := hk
    refine ⟨A,fun s => ?_⟩
    filter_upwards [(tendsto_atTop_add_const_right atTop s ht).eventually hA] with i hi
    exact hi (b i)
  obtain ⟨K,hK,hM⟩ := h
  obtain ⟨_,_,hq⟩ := a.panels
  obtain ⟨U,hU⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  exact Contact.windows (hd.budget a ha.1 hp hz he hb) hU (hq.strips b) (hM U hU) hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
