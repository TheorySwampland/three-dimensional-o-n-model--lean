module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clearance.Local
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each branch meeting the frontier lies entirely on it.
The radial speed estimate therefore reaches an actual point of
the frontier, with constants independent of the clearance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance

open Set Metric Transverse
open scoped ComplexConjugate Topology Classical

variable {p q c x y z u v : ℂ} {r s t d ρ ε a K R : ℝ}

variable {i j : ℂ × ℝ} {L : Finset (ℂ × ℝ)} {n : ℕ}

variable {N : Set ℂ}
variable (w : Window L N c s a R ρ n)

include w

theorem Window.travel (hi : i ∈ L) (hx : dist x i.1 = i.2) (hw : |dist x c-ρ| < a*s)
    (hf : x ∈ frontier N) :
    ∃ z ∈ frontier N, dist z c = ρ ∧ dist x z ≤ (8/a)*|dist x c-ρ| := by
  let b := side i.1 c x
  let V := ball ρ (a*s)
  let f := arc i.1 c i.2 b
  have hs := w.fine.pos
  have hu := mul_pos w.fine.width hs
  have hr := (pow_pos hs 4).trans_le (w.family.lower i hi)
  have hh (t : ℝ) (ht : t ∈ V) :
      dist (f t) i.1 = i.2 ∧ dist (f t) c = t ∧ side i.1 c (f t) = b := by
    have hv : |t-ρ| < a*s := by rw [← Real.dist_eq]; exact mem_ball.mp ht
    exact (w.clear.sides hi hx hw hv).arc hu b
  have hm : dist x c ∈ V := mem_ball.mpr (by rwa [Real.dist_eq])
  have he : x ∈ f '' V := by
    obtain ⟨hd,ht,hb⟩ := hh _ hm
    have hv := w.clear.sides hi hx hw hw
    have hp : 0 < dist c i.1 := by linarith only [hv.upper,hv.left,hu]
    exact ⟨_,hm,unique hd hx ht (dist_pos.mp hp) hb⟩
  have hk : ρ ∈ V := mem_ball_self hu
  obtain ⟨hz,ht,hb⟩ := hh _ hk
  refine ⟨f ρ,?_,ht,w.clear.speed w.fine hi hx hw hz ht hb.symm⟩
  have hc : IsPreconnected (f '' V) :=
    (convex_ball ρ (a*s)).isPreconnected.image _ (continuous_arc ..).continuousOn
  have hl : ∀ z ∈ f '' V, ∀ᶠ y in 𝓝[f '' V] z, z ∈ frontier N ↔ y ∈ frontier N := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases h : f t ∈ frontier N
    · obtain ⟨hd,ht',_⟩ := hh _ ht
      have ha : |dist (f t) c-ρ| < a*s := by
        rw [ht',← Real.dist_eq]
        exact mem_ball.mp ht
      have hv := w.simple hi hd ha h (pow_pos hs 12) le_rfl
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds (f t) (pow_pos hs 12))] with y hy hy'
      obtain ⟨u,hu,rfl⟩ := hy
      exact iff_of_true h (hv.front hr (hh _ hu).1 hy')
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (isClosed_frontier.isOpen_compl.mem_nhds h)] with y hy
    exact iff_of_false h hy
  exact (hc.induction₂ (fun z y => z ∈ frontier N ↔ y ∈ frontier N) hl
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm)
    he (mem_image_of_mem f hk)).mp hf

theorem Window.separated (hx : x ∈ frontier N) (hy : y ∈ frontier N)
    (hz : dist x c = ρ) (ht : dist y c = ρ) (hne : x ≠ y) : s^12 ≤ dist x y := by
  by_contra! hd
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (w.cover hx)
  obtain ⟨j,hj,hy'⟩ := mem_iUnion₂.mp (w.cover hy)
  have hu := mul_pos w.fine.width w.fine.pos
  have hw : |dist x c-ρ| < a*s := by simpa only [hz,sub_self,abs_zero] using hu
  obtain rfl := w.isolate hi (mem_sphere.mp hx') hw hj (mem_sphere.mp hy') hd.le
  have v := w.clear.sides hi (mem_sphere.mp hx') hw (show |ρ-ρ| < a*s by simpa using hu)
  have hc : 0 < dist c i.1 := by linarith only [v.upper,v.left,hu]
  have hh := (v.height hu (mem_sphere.mp hx') hz).2
  have h : side i.1 c x ≠ side i.1 c y := fun h =>
    hne (unique (mem_sphere.mp hx') (mem_sphere.mp hy') (hz.trans ht.symm) (dist_pos.mp hc) h)
  have he : |(align i.1 c x).im| ≤ |(align i.1 c x - align i.1 c y).im| := by
    rw [Complex.sub_im]
    unfold side at h
    by_cases hp : 0 ≤ (align i.1 c x).im
    · have hq : ¬ 0 ≤ (align i.1 c y).im := fun hq =>
        h ((decide_eq_true hp).trans (decide_eq_true hq).symm)
      rw [abs_of_nonneg hp]
      exact le_trans (by linarith only [le_of_not_ge hq]) (le_abs_self _)
    have hq : 0 ≤ (align i.1 c y).im := by
      by_contra hn
      exact h ((decide_eq_false hp).trans (decide_eq_false hn).symm)
    rw [abs_of_nonpos (le_of_not_ge hp)]
    exact le_trans (by linarith only [hq]) (neg_le_abs _)
  have hk := he.trans (Complex.abs_im_le_norm _)
  rw [← dist_eq_norm,align_dist] at hk
  linarith only [hk,hh,mul_lt_mul_of_pos_right hd hc,
    mul_le_mul_of_nonneg_right w.fine.thin hc.le,mul_pos hu hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance
