module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Continuous
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Smoothing

/-! Uniform control of repeated windows at a returning pair. The upper
bound uses continuity on a fixed pair of smooth covers. The lower bound
uses convergence of the point reading itself. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Collision.Split (bump bump_at bump_concentrates)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Return (Tail)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {Δ : ℝ}
    {ι : Type*} {L : Filter ι} {V : ι → Tail} {F : Tail → FieldLaw 2}

private theorem twice_radius : Tendsto (fun n => 2 * Rotation.radius n) atTop (𝓝 0) := by
  simpa only [mul_zero] using Rotation.radius_tendsto.const_mul 2

private theorem upper (h : ∀ U, Snapshot ν S z (F U) U) {U}
    (ht : Tendsto V L (𝓝 U)) (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    {b : ℝ} (hb : reading (F U) k x y < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in L, ∀ f g, IsUnitBumpAt f x δ → IsUnitBumpAt g y δ →
      repeated (F (V i)) k f g < b := by
  obtain ⟨d,C,hd,_,hc⟩ := compare_covers_on (h U).toSeparatedBound k hxy
  have ha := (h U).repeat_reading k hxy _ _ (bump_concentrates x) (bump_concentrates y)
  obtain ⟨n,hn,hn'⟩ := ((twice_radius.eventually_lt_const hd).and
    ((ha.add (twice_radius.const_mul C)).eventually_lt_const (by rwa [mul_zero,add_zero] : _ < b))).exists
  have hp := bump_at x n
  have hq := bump_at y n
  obtain ⟨u,hu,hx⟩ := Split.smoothing (Rotation.radius_pos n) hp
  obtain ⟨v,hv,hy⟩ := Split.smoothing (Rotation.radius_pos n) hq
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun t : ℝ => repeated (F U) k (bump x n + t • u) (bump y n + t • v))
      (𝓝[>] 0) (𝓝 (repeated (F U) k (bump x n) (bump y n))) := by
    simpa only [Function.comp_def,zero_smul,add_zero] using
      ((continuous_repeated_add_smul (h U).regular.products k (bump x n) u (bump y n) v).tendsto
        (0,0)).comp (h₀.prodMk_nhds h₀)
  have hsmall := (hm.add_const (C * (2 * Rotation.radius n))).eventually_lt_const hn'
  obtain ⟨t,ht',ht₀⟩ := (hsmall.and self_mem_nhdsWithin).exists
  obtain ⟨r,hr,hf⟩ := hx t ht₀
  obtain ⟨s,hs,hg⟩ := hy t ht₀
  have hw := ((continuous_repeated_on h k (bump x n + t • u)
    (bump y n + t • v)).tendsto U).comp ht
  refine ⟨min d (min r s), lt_min hd (lt_min hr hs), ?_⟩
  filter_upwards [(hw.add_const (C * (2 * Rotation.radius n))).eventually_lt_const ht']
    with i hi f g hf' hg'
  exact lt_of_le_of_lt (hc (h (V i)) hn.le (hf'.mono (min_le_left _ _))
    (hg'.mono (min_le_left _ _)) (window_perturb hp hu ht₀) (window_perturb hq hv ht₀)
    (hf f (hf'.mono ((min_le_right _ _).trans (min_le_left _ _))))
    (hg g (hg'.mono ((min_le_right _ _).trans (min_le_right _ _))))) hi

/-- The same support radius works for every pair of probability windows
along the return, once the two-center reading returns. -/
theorem repeated_uniform_on (h : ∀ U, Snapshot ν S z (F U) U) {U}
    (ht : Tendsto V L (𝓝 U)) (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    (hr : Tendsto (fun i => reading (F (V i)) k x y) L (𝓝 (reading (F U) k x y)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in L, ∀ f g, IsUnitBumpAt f x δ → IsUnitBumpAt g y δ →
      dist (repeated (F (V i)) k f g) (reading (F U) k x y) < ε := by
  obtain ⟨s,hs,hu⟩ := upper h ht k hxy (lt_add_of_pos_right _ he)
  obtain ⟨d,C,hd,_,hl⟩ := reading_le_bump_on (h U).toSeparatedBound k hxy
  obtain ⟨n,hn,hn',hn''⟩ := ((Rotation.radius_tendsto.eventually_lt_const hs).and
    ((twice_radius.eventually_lt_const hd).and
      ((twice_radius.const_mul C).eventually_lt_const (by rwa [mul_zero] : _ < ε)))).exists
  have hlt : reading (F U) k x y - ε < reading (F U) k x y - C * (2 * Rotation.radius n) :=
    sub_lt_sub_left hn'' _
  refine ⟨Rotation.radius n,Rotation.radius_pos n,?_⟩
  filter_upwards [hu,(hr.sub_const _).eventually_const_lt hlt] with i hi hi' f g hf hg
  have hlow := hi'.trans_le (sub_le_iff_le_add.mpr
    (hl (h (V i)) (Rotation.radius_pos n) hn'.le hf hg))
  have hhigh := hi f g (hf.mono hn.le) (hg.mono hn.le)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlow,hhigh]

theorem repeated_uniform (h : ∀ U, Sample ν S z (F U) Δ U) {U}
    (ht : Tendsto V L (𝓝 U)) (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    (hr : Tendsto (fun i => reading (F (V i)) k x y) L (𝓝 (reading (F U) k x y)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in L, ∀ f g, IsUnitBumpAt f x δ → IsUnitBumpAt g y δ →
      dist (repeated (F (V i)) k f g) (reading (F U) k x y) < ε :=
  repeated_uniform_on (fun U => (h U).snapshot) ht k hxy hr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
