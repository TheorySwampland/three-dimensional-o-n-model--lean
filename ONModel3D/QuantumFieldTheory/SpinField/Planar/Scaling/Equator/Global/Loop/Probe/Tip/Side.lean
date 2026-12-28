module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Cost

/-! The two endpoints of a pressure difference. At a fixed short
arc the entire range of lengths is dominated by its two extreme
histories, so the unweighted price is taken at a single pair of arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {S : Finset Sweep.Site → ℝ} {M R d r a b u v : ℝ} {n : ℕ}

def gap (S : Finset Sweep.Site → ℝ) (d r u φ : ℝ) :=
  angular S d r u φ - angular S d r (π/2) φ

def ends (S : Finset Sweep.Site → ℝ) (d r u b : ℝ) :=
  (∫ φ in Ioo 0 b, gap S d r u φ) + (∫ φ in Ioo (π-b) π, gap S d r u φ)

theorem gap_nonneg (h : Gap d r) (hs : StripEntropy S M) (hu : u ∈ Icc 0 (π/2))
    (φ : ℝ) : 0 ≤ gap S d r u φ :=
  sub_nonneg.mpr (angular_anti h hs.submod hs.site hu
    ⟨(half_pos pi_pos).le,le_rfl⟩ hu.2 φ)

theorem gap_integrable (hm : SiteBound S M) (d r u x y : ℝ) :
    IntervalIntegrable (gap S d r u) volume x y :=
  (angular_integrable hm d r u x y).sub (angular_integrable hm d r (π/2) x y)

theorem sin_le_ends {φ : ℝ} (hφ : φ ∈ Ioo 0 a ∪ Ioo (π-a) π) : sin φ ≤ a := by
  rcases hφ with h|h
  · exact (sin_le h.1.le).trans h.2.le
  rw [← sin_pi_sub]
  exact (sin_le (sub_nonneg.mpr h.2.le)).trans (by linarith only [h.1])

theorem side (h : Gap d r) (hs : StripEntropy S M) (hu : u ∈ Icc 0 (π/2))
    {x y z w : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y)
    (hx : Ioo x y ⊆ Ioo 0 a ∪ Ioo (π-a) π) (hz : Ioo x y ⊆ Ioo z w) :
    band S d r x y (π/2) - band S d r x y u ≤ a * ∫ φ in Ioo z w, gap S d r u φ := by
  have hi : IntegrableOn (gap S d r u) (Ioo z w) :=
    (gap_integrable hs.site ..).1.mono_set Ioo_subset_Ioc_self
  have hm := density_integrable hs.site d r (π/2) x y
  have hn := density_integrable hs.site d r u x y
  have hf : IntegrableOn (fun φ => density S d r (π/2) φ - density S d r u φ) (Ioo x y) :=
    (hm.1.sub hn.1).mono_set Ioo_subset_Ioc_self
  have ht := setIntegral_mono_set hi (.of_forall (gap_nonneg h hs hu)) hz.eventuallySubset
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht ha)
  rw [band,band,← intervalIntegral.integral_sub hm hn,
    intervalIntegral.integral_of_le hxy,integral_Ioc_eq_integral_Ioo,← integral_const_mul]
  refine setIntegral_mono_on hf ((hi.mono_set hz).const_mul a) measurableSet_Ioo ?_
  intro φ hφ
  rw [density,density,← mul_sub,sub_sub_sub_cancel_left]
  exact mul_le_mul_of_nonneg_right (sin_le_ends (hx hφ)) (gap_nonneg h hs hu φ)

theorem rim_eq (hm : SiteBound S M) (d r a u : ℝ) :
    rim S d r a u = band S d r 0 a u + band S d r (π-a) π u := by
  unfold rim band
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hm d r u 0 (π-a)) (density_integrable hm d r u (π-a) π),
    ← intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hm d r u 0 a) (density_integrable hm d r u a (π-a))]
  ring

theorem rim_le (h : Gap d r) (hs : StripEntropy S M) (hu : u ∈ Icc 0 (π/2))
    (ha : 0 ≤ a) (hb : a ≤ b) :
    rim S d r a (π/2) - rim S d r a u ≤ a * ends S d r u b := by
  rw [rim_eq hs.site,rim_eq hs.site,add_sub_add_comm,ends,mul_add]
  exact add_le_add
    (side h hs hu ha ha subset_union_left (Ioo_subset_Ioo le_rfl hb))
    (side h hs hu ha (sub_le_self _ ha) subset_union_right
      (Ioo_subset_Ioo (sub_le_sub_left hb _) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip
end
