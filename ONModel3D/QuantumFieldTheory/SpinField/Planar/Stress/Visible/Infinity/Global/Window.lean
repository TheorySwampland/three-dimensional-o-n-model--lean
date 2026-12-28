module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Flux

/-! # Cutoffs for individual legs and for a full annulus -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor.Global

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

section

open Sphere (Reading)
open scoped Classical

variable {m : ℕ} {l : Fin m → Fin 2} {y : Config 2 m} {T : Moving} {F : Reading}
    {x p : Point 2} {r R Δ : ℝ} {g k : RealTest} {a : Fin 3}

def scaled (p : Point 2) (r : ℝ) (x : Point 2) : ℝ :=
  Visitor.cutoff (r⁻¹ • (x-p))

theorem scaled_smooth (p : Point 2) (r : ℝ) : ContDiff ℝ ∞ (scaled p r) :=
  cutoff_smooth.comp (show ContDiff ℝ ∞ (fun x : Point 2 => r⁻¹ • (x-p)) by fun_prop)

theorem scaled_one (hr : 0 < r) (hx : radius (x-p) ≤ r) :
    scaled p r x = 1 := by
  apply cutoff_one
  rw [Geometry.radius_smul (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_one]
  exact hx

theorem scaled_zero (hr : 0 < r) (hx : 2*r ≤ radius (x-p)) :
    scaled p r x = 0 := by
  apply cutoff_zero
  rw [Geometry.radius_smul (inv_pos.mpr hr).le,le_inv_mul_iff₀ hr,mul_comm]
  exact hx

theorem scaled_support (p : Point 2) (hr : 0 < r) :
    tsupport (scaled p r) ⊆ {x | radius (x-p) ≤ 2*r} := by
  apply closure_minimal _ (isClosed_le (Geometry.continuous_radius.comp
    (continuous_id.sub continuous_const)) continuous_const)
  exact fun _ h => le_of_not_gt fun e => h (scaled_zero hr e.le)

theorem scaled_compact (p : Point 2) (hr : 0 < r) : HasCompactSupport (scaled p r) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (2*r))
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (Collision.norm_le_radius _).trans (scaled_support p hr (subset_tsupport _ hx))

def window (p : Point 2) (hr : 0 < r) : RealTest :=
  (scaled_compact p hr).toSchwartzMap (scaled_smooth p r)

theorem window_apply (p : Point 2) (hr : 0 < r) (x : Point 2) :
    window p hr x = scaled p r x := rfl

theorem window_inside (p : Point 2) (hr : 0 < r) (h : 2*r < R) :
    Inside (window p hr) p R :=
  fun _ hx => lt_of_le_of_lt (scaled_support p hr hx) h

theorem window_one (hr : 0 < r) (hx : radius (x-p) < r) :
    ∀ᶠ z in 𝓝 x, window p hr z = 1 := by
  have hc : Continuous (fun z => radius (z-p)) :=
    Geometry.continuous_radius.comp (continuous_id.sub continuous_const)
  filter_upwards [hc.continuousAt.eventually_lt_const hx] with z hz using scaled_one hr hz.le

theorem window_center (p : Point 2) (hr : 0 < r) :
    ∀ᶠ z in 𝓝 p, window p hr z = 1 :=
  window_one hr (by simpa [radius] using hr)

theorem window_zero (hr : 0 < r) (hx : 2*r < radius (x-p)) :
    ∀ᶠ z in 𝓝 x, window p hr z = 0 := by
  have hc : Continuous (fun z => radius (z-p)) :=
    Geometry.continuous_radius.comp (continuous_id.sub continuous_const)
  filter_upwards [hc.continuousAt.eventually_const_lt hx] with z hz using scaled_zero hr hz.le

def ClearShell (y : Config 2 m) (r : ℝ) : Prop :=
  ∀ i, radius (y i) < r ∨ 2*r < radius (y i)

theorem ClearShell.flat (he : ClearShell y r) (hr : 0 < r) : Flat y (window 0 hr) := by
  refine ⟨scaled_compact _ hr,⟨1,window_center _ hr⟩,?_⟩
  intro i
  rcases he i with h|h
  · exact ⟨1,window_one hr (by rwa [sub_zero])⟩
  · exact ⟨0,window_zero hr (by rwa [sub_zero])⟩

theorem ClearShell.separated (he : ClearShell y r) (hy : Function.Injective (withCenter y))
    (hr : 0 < r) {u : Point 2} (hu : u ∈ unitShell) :
    Function.Injective (withCenter (Fin.cons (r • u) y)) := by
  have hh : r ≤ radius (r • u) ∧ radius (r • u) ≤ 2*r := by
    rw [Geometry.radius_smul hr.le, mul_comm 2]
    exact ⟨le_mul_of_one_le_right hr.le hu.1,mul_le_mul_of_nonneg_left hu.2 hr.le⟩
  refine Compact.injective_withCenter_cons.mpr ⟨?_,?_,hy⟩
  · intro e
    rw [e] at hh
    have h0 := hh.1
    simp [radius] at h0
    exact hr.not_ge h0
  intro i hi
  rw [hi] at hh
  exact (he i).elim (not_lt.mpr hh.1) (not_lt.mpr hh.2)

end

section

open Sphere (Reading)
open scoped Classical

variable {m : ℕ} {l : Fin m → Fin 2} {y : Config 2 m} {T : Moving} {F : Reading}
    {x p : Point 2} {r R Δ : ℝ} {g k : RealTest} {a : Fin 3}

theorem one_leg (h : Law punctured Δ F T) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) (a : Fin 3) (i : Fin m) :
    ∃ k : RealTest, HasCompactSupport ⇑k ∧ (∀ᶠ z in 𝓝 (0 : Point 2), k z = 0) ∧
      (∀ j, ∀ᶠ z in 𝓝 (y j), k z = if j = i then 1 else 0) ∧
      localFlux T l y k a = legAction Δ (F m l) y i a := by
  obtain ⟨hi,ho⟩ := centered_iff.mp hy
  obtain ⟨d,hd,h0,hs⟩ := small_ball y (show y i ≠ 0 from ho i)
  have hu : 0 < d/4 := by positivity
  have hv : 2*(d/4) < d := by linarith
  let k := window (y i) hu
  have hK := window_inside (y i) hu hv
  refine ⟨k,hK.compact,window_zero hu ?_,?_,
    h.leg l y hi ho i a k (y i) d hd (away_origin h0) hK (window_center _ hu)
      (fun j hj => hs j (hi.ne hj))⟩
  · rw [zero_sub,Geometry.radius_neg]
    exact hv.trans h0
  · intro j
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact window_center _ hu
    rw [ite_eq_right hj]
    exact window_zero hu (hv.trans (hs j (hi.ne hj)))

theorem marked (h : Law punctured Δ F T) (hT : Regular T) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) (a : Fin 3) (s : Finset (Fin m))
    (hg : HasCompactSupport ⇑g) (ho : ∀ᶠ x in 𝓝 (0 : Point 2), g x = 0)
    (hn : ∀ i, ∀ᶠ x in 𝓝 (y i), g x = if i ∈ s then 1 else 0) :
    localFlux T l y g a = ∑ i ∈ s, legAction Δ (F m l) y i a := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.sum_empty]
    exact remove h hT l hy a hg ho (by simpa using hn)
  | @insert i s hi ih =>
    obtain ⟨k,hk,hk0,hki,hk'⟩ := one_leg h l hy a i
    have h₁ : Flat y g := ⟨hg,⟨0,ho⟩,fun j => ⟨_,hn j⟩⟩
    have h₂ : Flat y k := ⟨hk,⟨0,hk0⟩,fun j => ⟨_,hki j⟩⟩
    have hc : HasCompactSupport ⇑(g-k) := hg.sub hk
    have h0 : ∀ᶠ x in 𝓝 (0 : Point 2), (g-k) x = 0 := by
      filter_upwards [ho,hk0] with x hx hx' using by simp [sub_apply,hx,hx']
    have hv (j : Fin m) : ∀ᶠ x in 𝓝 (y j), (g-k) x = if j ∈ s then 1 else 0 := by
      filter_upwards [hn j,hki j] with x hx hx'
      by_cases hji : j = i
      · subst j
        simp [sub_apply,hx,hx',hi]
      simp [sub_apply,hx,hx',hji]
    have hh := ih hc h0 hv
    rw [flux_sub hT l hy a h₁ h₂, hk'] at hh
    rw [Finset.sum_insert hi,add_comm]
    exact sub_eq_iff_eq_add.mp hh

theorem balance (h : Law punctured Δ F T) (hT : Regular T)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y)) (a : Fin 3)
    (hr : 0 < r) (he : ClearShell y r) (hR : 0 < R) (hlarge : ∀ i, radius (y i) < R) :
    localFlux T l y (window 0 hR) a - localFlux T l y (window 0 hr) a =
      ∑ i, if 2*r < radius (y i) then legAction Δ (F m l) y i a else 0 := by
  have hR' : ClearShell y R := fun i => .inl (hlarge i)
  rw [← flux_sub hT l hy a (hR'.flat hR) (he.flat hr), ← Finset.sum_filter]
  refine marked h hT l hy a _ ((hR'.flat hR).compact.sub (he.flat hr).compact) ?_ ?_
  · filter_upwards [window_center 0 hR,window_center 0 hr] with x hu hv
    simp only [sub_apply,hu,hv,sub_self]
  intro i
  have hu := window_one (x := y i) (p := 0) hR (by rw [sub_zero]; exact hlarge i)
  rcases he i with hi | hi
  · have hl : ¬ 2*r < radius (y i) := by linarith
    filter_upwards [hu,window_one (x := y i) (p := 0) hr (by rwa [sub_zero])] with x hx hx'
    simp [sub_apply,hx,hx',hl]
  filter_upwards [hu,window_zero (x := y i) (p := 0) hr (by rwa [sub_zero])] with x hx hx'
  simp [sub_apply,hx,hx',hi]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor.Global
end
