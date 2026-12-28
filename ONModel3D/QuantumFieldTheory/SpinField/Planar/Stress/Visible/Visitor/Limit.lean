module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Point

/-!
# Bounds after independent successive contractions

At a fixed order the prediction constant is common to all sufficiently
small widths. The mesh schedule of the packet can depend on the fixed
widths and on its locations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planeNorm PlaneBound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ R p ρ D : ℝ} {F : Reading} {Z : Split} {k m : ℕ}
    {y : Config 2 m}

def Sampled (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (p : ℝ) (Z : Split) (k : ℕ) : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ < r →
    ∀ bs : List (Point 2), bs.length = k → ∀ᶠ w in successive bs.length,
      (∀ u ∈ shell bs.length, Tested ν z p C ρ bs u (Z bs ρ w u)) ∧
        ∀ a : PlaneWord ρ, ContinuousOn
          (fun u => Z bs ρ w u a.length a.label a.point) (shell bs.length)

theorem Single.point (h : Single Δ R F Z) (hs : Sampled ν z p Z k)
    (hc : Compact.ProductControl ν D) (hD : 0 < D) (hz : SpinPrediction z)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ bs : List (Point 2), bs.length = k →
        |actions Δ bs (F m l) y| ≤ B * ρ ^ ((k:ℝ) - p) * size bs := by
  obtain ⟨C,r,hC,hr,hb⟩ := hs
  obtain ⟨δ,hδ⟩ := exists_clear hy
  obtain ⟨E,hE,he⟩ := magnetic_packet hz hδ.pos
  have hmass : 0 ≤ volume.real (shell k) := measureReal_nonneg
  refine ⟨(D^(k+1+m) * C^(k+1) * E^m) * (volume.real (shell k) + 1),by positivity,?_⟩
  filter_upwards [exterior_eventually hy,Ioo_mem_nhdsGT h.positive,Ioo_mem_nhdsGT hr,
    Ioo_mem_nhdsGT hδ.pos] with ρ hext hρ hρ' hρ'' bs hbs
  subst k
  have ha := (h.iterate bs hρ.1 hρ.2 l hext).abs
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at ha
  apply le_of_tendsto ha
  filter_upwards [hb ρ hρ.1 hρ'.2 bs rfl] with w hw
  rw [flux,abs_mul,abs_of_pos (pow_pos hρ.1 _)]
  apply scale_bound hρ.1 (by positivity) (size_nonneg _)
  exact fun u hu => (hw.1 u hu).point hc hD hρ.1 hρ''.2 hu l hδ hext (he l y)

theorem Single.actions_zero (h : Single Δ R F Z) (bs : List (Point 2))
    (hs : Sampled ν z p Z bs.length) (hc : Compact.ProductControl ν D)
    (hD : 0 < D) (hz : SpinPrediction z) (hk : p < bs.length) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) :
    actions Δ bs (F m l) y = 0 := by
  obtain ⟨C,_,hb⟩ := h.point hs hc hD hz l hy
  have ht : Tendsto (fun ρ : ℝ => ρ ^ ((bs.length:ℝ)-p)) (𝓝[>] 0) (𝓝 0) := by
    have hu := (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).rpow_const (p := (bs.length:ℝ)-p)
      (Or.inr (sub_nonneg.mpr hk.le))
    rw [Real.zero_rpow (sub_pos.mpr hk).ne'] at hu
    exact hu.mono_left nhdsWithin_le_nhds
  have hl := (ht.const_mul C).mul_const (size bs)
  rw [mul_zero,zero_mul] at hl
  exact abs_nonpos_iff.mp (ge_of_tendsto hl (hb.mono fun _ hρ => hρ bs rfl))

theorem Single.integral_limit (h : Single Δ R F Z) (hρ : 0 < ρ) (hR : ρ < R)
    (bs : List (Point 2)) {ι : Type} [Fintype ι] (a : ι → PlaneWord ρ) (w : ι → ℝ) :
    Tendsto (fun d => |∑ i, w i * flux Z bs ρ d (a i).length (a i).label (a i).point|)
      (successive bs.length)
      (𝓝 |∑ i, w i * actions Δ bs (F (a i).length (a i).label) (a i).point|) := by
  have ht := (tendsto_finsetSum Finset.univ fun i _ =>
    (h.iterate bs hρ hR (a i).label (plane_exterior hρ (a i))).const_mul (w i)).abs
  simp only [mul_left_comm (w _) ((-1:ℝ)^bs.length),← Finset.mul_sum,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at ht
  exact ht

/-- Formula (6) of the single-active-stress argument. Neither the
linear combination nor its length enters the constant. -/
theorem Single.plane (h : Single Δ R F Z) (hs : Sampled ν z p Z k)
    (hν : IsFreeBoundaryState betaChi ν) (hm : ∀ m, HasSpinKernelLimit ν z K m)
    (hc : Compact.ProductControl ν D) (hD : 0 < D) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∀ bs : List (Point 2), bs.length = k →
      ∀ {ι : Type} [Fintype ι] (a : ι → PlaneWord ρ) (w : ι → ℝ),
        |∑ i, w i * actions Δ bs (F (a i).length (a i).label) (a i).point| ≤
          B * ρ ^ ((k:ℝ) - p) * (size bs * planeNorm K ρ a w) := by
  obtain ⟨C,r,hC,hr,hb⟩ := hs
  have hmass : 0 ≤ volume.real (shell k) := measureReal_nonneg
  refine ⟨(D^(k+1) * C^(k+1)) * (volume.real (shell k) + 1),min R r,by positivity,
    lt_min h.positive hr,?_⟩
  intro ρ hρ hρ' bs hbs ι _ a w
  subst k
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hρ'
  apply le_of_tendsto (h.integral_limit hρ h₁ bs a w)
  filter_upwards [hb ρ hρ h₂ bs rfl] with d hd
  let g := fun i u => Z bs ρ d u (a i).length (a i).label (a i).point
  have hi (i) : IntegrableOn (fun u => w i * g i u) (shell bs.length) :=
    ((hd.2 (a i)).integrableOn_compact (compact_shell _)).const_mul _
  have he : (∑ i, w i * flux Z bs ρ d (a i).length (a i).label (a i).point) =
      ρ ^ (4*bs.length) * ∫ u in shell bs.length, ∑ i, w i * g i u := by
    rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,flux]
    exact mul_left_comm _ _ _
  rw [he,abs_mul,abs_of_pos (pow_pos hρ _)]
  apply scale_bound hρ (by positivity) (mul_nonneg (size_nonneg _) (Real.sqrt_nonneg _))
  exact fun u hu => (hd.1 u hu).plane hν hm hc hD hC hρ hu a w

theorem Single.plane_bound (h : Single Δ R F Z) (hs : Sampled ν z p Z k)
    (hν : IsFreeBoundaryState betaChi ν) (hm : ∀ m, HasSpinKernelLimit ν z K m)
    (hc : Compact.ProductControl ν D) (hD : 0 < D) (i : Fin 3) :
    PlaneBound K p k (fun m l => power Δ i k (F m l)) := by
  obtain ⟨C,r,hC,hr,hb⟩ := h.plane hs hν hm hc hD
  refine ⟨C,r,hC,hr,?_⟩
  intro ρ hρ hρ' ι _ a w
  simpa only [actions_axis, size_axis, one_mul] using
    hb ρ hρ hρ' (List.replicate k (axis i)) (List.length_replicate ..) a w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
