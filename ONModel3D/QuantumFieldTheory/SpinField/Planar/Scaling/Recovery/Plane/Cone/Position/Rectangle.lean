module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The even lattice displacement follows its physical limit,
and a compact observation rectangle can move within the open target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open Filter Finset UniqueCFT.Entropy
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light.Plane (samplePoint rectangle mem_rectangle compact_rectangle)
open scoped Topology

def shiftPatch (d : ℕ → Sweep.Site) (P : Light.Patch) : Light.Patch :=
  fun n m => (P n m).map (Equiv.addLeft (d n)).toEmbedding

private theorem sample_add (t : ℕ → ℝ) (n : ℕ) (x u : Sweep.Site) :
    samplePoint t n (x+u) = samplePoint t n x + samplePoint t n u := by
  simp only [samplePoint,map_add,smul_add]

private theorem clamp {a b e x : ℝ} (hab : a ≤ b) (he : 0 ≤ e)
    (hl : a-e ≤ x) (hu : x ≤ b+e) :
    a ≤ max a (min b x) ∧ max a (min b x) ≤ b ∧ |x - max a (min b x)| ≤ e := by
  refine ⟨le_max_left ..,max_le hab (min_le_left ..),abs_le.mpr ⟨?_,?_⟩⟩
  · have h : max a (min b x) ≤ x+e :=
      max_le (by linarith only [hl]) ((min_le_right ..).trans (le_add_of_nonneg_right he))
    linarith only [h]
  · have h : x-e ≤ max a (min b x) :=
      (le_min (by linarith only [hu]) (sub_le_self _ he)).trans (le_max_right ..)
    linarith only [h]

private theorem rectangle_margin {a b : ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hab : rectangle a b ⊆ D) (hr : a.re ≤ b.re) (hi : a.im ≤ b.im) :
    ∃ e : ℝ, 0 < e ∧ rectangle (a - ⟨e,e⟩) (b + ⟨e,e⟩) ⊆ D := by
  obtain ⟨δ,hδ,h⟩ := (compact_rectangle a b).exists_cthickening_subset_open hD hab
  let e := δ/2
  have he : 0 < e := half_pos hδ
  refine ⟨e,he,?_⟩
  intro z hz
  have hh := mem_rectangle.mp hz
  have hr' := clamp hr he.le hh.1.1 hh.2.1
  have hi' := clamp hi he.le hh.1.2 hh.2.2
  let q : ℂ := ⟨max a.re (min b.re z.re),max a.im (min b.im z.im)⟩
  have hq : q ∈ rectangle a b :=
    mem_rectangle.mpr ⟨⟨hr'.1,hi'.1⟩,⟨hr'.2.1,hi'.2.1⟩⟩
  apply h (Metric.mem_cthickening_of_dist_le z q δ _ hq ?_)
  rw [dist_eq_norm]
  calc
    _ ≤ |(z-q).re| + |(z-q).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ e+e := add_le_add hr'.2.2 hi'.2.2
    _ = δ := add_halves δ

theorem shift_inRect {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    (hv : (V : Filter Light.Index) ≤ Light.mesh U) {t : ℕ → ℝ} {d : ℕ → Sweep.Site} {y : ℂ}
    (hd : Tendsto (fun n => samplePoint t n (d n)) U (𝓝 y))
    {D : Set ℂ} (hD : IsOpen D) {P : Light.Patch}
    (hP : Light.Plane.InRect V t ((·+y) ⁻¹' D) P) :
    Light.Plane.InRect V t D (shiftPatch d P) := by
  obtain ⟨a,b,hab,hp⟩ := hP
  by_cases ho : a.re ≤ b.re ∧ a.im ≤ b.im
  · have hsub : rectangle (a+y) (b+y) ⊆ D := by
      intro z hz
      have hh := mem_rectangle.mp hz
      have hxy : z-y ∈ rectangle a b := by
        simp only [Complex.add_re,Complex.add_im] at hh
        rw [mem_rectangle,Complex.sub_re,Complex.sub_im]
        exact ⟨⟨by linarith only [hh.1.1],by linarith only [hh.1.2]⟩,
          ⟨by linarith only [hh.2.1],by linarith only [hh.2.2]⟩⟩
      have he := hab hxy
      change (z-y)+y ∈ D at he
      simpa only [sub_add_cancel] using he
    obtain ⟨e,he,hE⟩ := rectangle_margin hD hsub
      (by simpa only [Complex.add_re] using add_le_add_left ho.1 y.re)
      (by simpa only [Complex.add_im] using add_le_add_left ho.2 y.im)
    refine ⟨a+y-⟨e,e⟩,b+y+⟨e,e⟩,hE,?_⟩
    have hnear : ∀ᶠ p : Light.Index in V, dist (samplePoint t p.1 (d p.1)) y < e :=
      hv (Light.eventually_mesh.mpr (((Metric.tendsto_nhds.mp hd) e he).mono fun _ hn =>
        Eventually.of_forall fun _ => Eventually.of_forall fun _ => hn))
    filter_upwards [hp,hnear] with p hh hn x hx
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    change samplePoint t p.1 (d p.1 + u) ∈ rectangle _ _
    rw [sample_add,mem_rectangle]
    have h := mem_rectangle.mp (hh u hu)
    rw [dist_eq_norm] at hn
    have hr' := abs_le.mp ((Complex.abs_re_le_norm (samplePoint t p.1 (d p.1) - y)).trans hn.le)
    have hi' := abs_le.mp ((Complex.abs_im_le_norm (samplePoint t p.1 (d p.1) - y)).trans hn.le)
    simp only [Complex.sub_re,Complex.sub_im] at hr' hi'
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    exact ⟨⟨by linarith only [h.1.1,hr'.1],by linarith only [h.1.2,hi'.1]⟩,
      ⟨by linarith only [h.2.1,hr'.2],by linarith only [h.2.2,hi'.2]⟩⟩
  · have hempty (z : ℂ) (hz : z ∈ rectangle a b) : False := by
      have h := mem_rectangle.mp hz
      exact ho ⟨h.1.1.trans h.2.1,h.1.2.trans h.2.2⟩
    refine ⟨a,b,fun z hz => (hempty z hz).elim,?_⟩
    filter_upwards [hp] with p hh x hx
    obtain ⟨u,hu,_⟩ := mem_map.mp hx
    exact (hempty _ (hh u hu)).elim

theorem offset_limit {U : Ultrafilter ℕ} {t : ℕ → ℝ} (ht : Tendsto t U atTop) (y : ℂ) :
    Tendsto (fun n => samplePoint t n (((2:ℕ) • halfSteps t y) n)) U (𝓝 y) := by
  let f (n : ℕ) := samplePoint t n (((2:ℕ) • halfSteps t y) n)
  have hc (n : ℕ) (i : Fin 2) :
      ((((2:ℕ) • halfSteps t y) n i : ℤ) : ℝ) = 2 * (halfSteps t y n i : ℝ) := by
    change ((2 • halfSteps t y n i : ℤ) : ℝ) = _
    norm_num [nsmul_eq_mul]
  have hr (n : ℕ) : (f n).re = 2 * (halfSteps t y n 0 : ℝ) / Real.exp (t n) := by
    dsimp only [f]
    rw [samplePoint,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Sweep.embed_re,hc,Real.exp_neg,div_eq_mul_inv,mul_comm]
  have hi (n : ℕ) : (f n).im = 2 * (halfSteps t y n 1 : ℝ) / Real.exp (t n) := by
    dsimp only [f]
    rw [samplePoint,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Sweep.embed_im,hc,Real.exp_neg,div_eq_mul_inv,mul_comm]
  have hre : Tendsto (fun n => (f n).re) U (𝓝 y.re) := by
    simpa only [hr,ite_true] using halfSteps_limit ht y 0
  have him : Tendsto (fun n => (f n).im) U (𝓝 y.im) := by
    have h1 : (1:Fin 2) ≠ 0 := by decide
    simpa only [hi,ite_eq_right h1] using halfSteps_limit ht y 1
  have hEquiv (z : ℂ) : Complex.equivRealProdCLM.symm (z.re,z.im) = z :=
    Complex.equivRealProdCLM.symm_apply_apply z
  simpa only [Function.comp_def,hEquiv] using
    (Complex.equivRealProdCLM.symm.continuous.tendsto (y.re,y.im)).comp (hre.prodMk_nhds him)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
