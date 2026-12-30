module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Place
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Orbit
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! A latitude moves the centres and radii of all its disks.
An interior probe of a sweep, or of the open part beyond another
sweep, stays inside for all sufficiently close latitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Filter Metric Set
open Loop (patch)
open Loop.Ratio (radius)
open Physical (arc thickness arc_nested)
open scoped Pointwise

variable {F G : patch → Set ℂ}

theorem detected_of_open (ho : IsOpen {p : patch × ℂ | p.2 ∈ F p.1})
    (hb : ∀ z, Bornology.IsBounded (F z)) : Detected F where
  opened z := ho.preimage (show Continuous (fun y : ℂ => (z,y)) from
    continuous_const.prodMk continuous_id)
  bounded := hb
  valid L := by
    apply IsOpen.measurableSet
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hk : IsCompact (closure L) := ((hb z).subset (subset_closure.trans hz)).isCompact_closure
    obtain ⟨U,V,hU,_,hz',hV,h⟩ := generalized_tube_lemma (isCompact_singleton (x := z)) hk ho (by
      rintro ⟨w,y⟩ ⟨hw,hy⟩
      change w = z at hw
      subst w
      exact hz hy)
    filter_upwards [hU.mem_nhds (hz' (mem_singleton _))] with w hw
    exact fun y hy => h (show (w,y) ∈ U ×ˢ V from ⟨hw,hV hy⟩)

/-- Both sides of a moving boundary have open incidence relations. -/
structure Moving (F : patch → Set ℂ) : Prop where
  bounded : ∀ z, Bornology.IsBounded (F z)
  inside : IsOpen {p : patch × ℂ | p.2 ∈ F p.1}
  outside : IsOpen {p : patch × ℂ | p.2 ∉ closure (F p.1)}

theorem Moving.detected (h : Moving F) : Detected F :=
  detected_of_open h.inside h.bounded

theorem Moving.wing (h : Moving F) (g : Moving G) :
    Detected fun z => G z \ closure (F z) :=
  detected_of_open (g.inside.inter h.outside) (fun z => (g.bounded z).subset sdiff_subset)

theorem continuous_orbit : Continuous (fun z : patch => orbit z) := by
  have hn : ∀ z : patch, Real.cos z.val.2 + Real.cos z.val.1 ≠ 0 := by
    intro z hz
    have h := orbit_pos z.property
    rw [orbit,hz,div_zero] at h
    exact lt_irrefl _ h
  have hx : Continuous (fun z : patch => z.val.1) := continuous_fst.comp continuous_subtypeVal
  have hy : Continuous (fun z : patch => z.val.2) := continuous_snd.comp continuous_subtypeVal
  exact (continuous_const.mul (Real.continuous_sin.comp hx)).div
    ((Real.continuous_cos.comp hy).add (Real.continuous_cos.comp hx)) hn

theorem continuous_thickness : Continuous (fun z : patch => thickness (radius z)) :=
  continuous_const.div (Loop.Ratio.continuous_radius.domRestrict.add continuous_const)
    (fun z => (add_pos (zero_lt_one.trans (ratio_mem z.property).1) one_pos).ne')

theorem moving_arc (a b : ℝ) : Moving (fun z => arc a b (radius z)) where
  bounded z := ((arc_nested a b).window (ratio_mem z.property)).bounded
  inside := by
    simp only [Physical.arc_eq_thickening,mem_thickening_iff_infEDist_lt]
    exact isOpen_lt (continuous_infEDist.comp continuous_snd)
      (ENNReal.continuous_ofReal.comp (continuous_thickness.comp continuous_fst))
  outside := by
    have ht (z : patch) : 0 < thickness (radius z) := (Physical.gap_one (ratio_mem z.property)).pos
    simp only [Physical.arc_eq_thickening,closure_thickening (ht _),mem_cthickening_iff,not_le]
    exact isOpen_lt (ENNReal.continuous_ofReal.comp (continuous_thickness.comp continuous_fst))
      (continuous_infEDist.comp continuous_snd)

theorem Moving.rotate (h : Moving F) (a : Circle) :
    Moving (fun z => rotation a ⁻¹' F z) where
  bounded z := by
    obtain ⟨C,hC⟩ := (h.bounded z).exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨C, fun w hw => ?_⟩
    simpa only [LinearIsometryEquiv.norm_map] using hC (rotation a w) hw
  inside := h.inside.preimage (continuous_fst.prodMk ((rotation a).continuous.comp continuous_snd))
  outside := by
    have he (z : patch) : closure (rotation a ⁻¹' F z) = rotation a ⁻¹' closure (F z) :=
      ((rotation a).toHomeomorph.preimage_closure (F z)).symm
    simp only [he,mem_preimage]
    exact h.outside.preimage (continuous_fst.prodMk ((rotation a).continuous.comp continuous_snd))

theorem Moving.placed (h : Moving F) : Moving (fun z => orbit z • F z) := by
  have hn (z : patch) := (orbit_pos z.property).ne'
  have hp : Continuous (fun p : patch × ℂ => (p.1,(orbit p.1)⁻¹ • p.2)) :=
    continuous_fst.prodMk ((continuous_orbit.inv₀ hn).comp continuous_fst |>.smul continuous_snd)
  refine ⟨fun z => (h.bounded z).smul₀ (orbit z),?_,?_⟩
  · simp only [mem_smul_set_iff_inv_smul_mem₀ (hn _)]
    exact h.inside.preimage hp
  · simp only [closure_smul₀' (hn _),mem_smul_set_iff_inv_smul_mem₀ (hn _)]
    exact h.outside.preimage hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
