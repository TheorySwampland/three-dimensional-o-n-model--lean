module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixed windows and a fixed stream are admissible on every fine mesh. The
roots are the cells of a large box which keep a distance from the windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Stress (position strain)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Response.Flux (Flat)
open Equator.Trace.Source.Local.Report.External (Region Supported)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open Selection.Observation.Estimate.Ward.Detector (point)
open Law (Spread half_floor)
open scoped Topology Classical

variable {m : ℕ} {f : Fin m → RealTest} {v : Fin m → Point 2} {P : Potential}

/-- Windows with separate compact supports, near which the stream moves
with one constant velocity. -/
structure Steady (f : Fin m → RealTest) (v : Fin m → Point 2) (P : Potential) : Prop where
  compact : ∀ i, HasCompactSupport ⇑(f i)
  apart : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))
  stream : ∀ i j, HasCompactSupport ⇑(P i j)
  steady : ∀ i, ∀ x ∈ tsupport ⇑(f i), Response.Flux.field (velocity P) =ᶠ[𝓝 x] fun _ => v i

/-- Uniform constants of a steady configuration. -/
structure Room (f : Fin m → RealTest) (v : Fin m → Point 2) (P : Potential) (r D : ℝ) : Prop where
  radius : 0 < r
  size : 0 < D
  apart : ∀ i j, i ≠ j → ∀ x ∈ tsupport ⇑(f i), ∀ y ∈ tsupport ⇑(f j), r ≤ ‖x - y‖
  flat : ∀ i, ∀ x ∈ tsupport ⇑(f i), Flat (Response.Flux.field (velocity P)) x (2*r) (v i)
  marks : ∀ i, ∀ x ∈ tsupport ⇑(f i), ‖x‖ ≤ D
  support : ∀ i j y, D ≤ ‖y‖ → P i j y = 0

theorem Steady.room (h : Steady f v P) : ∃ r D : ℝ, Room f v P r D := by
  have h₁ (i : Fin m) : ∃ r > (0:ℝ), ∀ x ∈ tsupport ⇑(f i),
      Flat (Response.Flux.field (velocity P)) x (2*r) (v i) := by
    let U := {x | Response.Flux.field (velocity P) =ᶠ[𝓝 x] fun _ => v i}
    have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx => Eventually.eventually_nhds hx
    obtain ⟨r,hr,hs⟩ := (h.compact i).isCompact.exists_cthickening_subset_open hU (h.steady i)
    refine ⟨r/2,half_pos hr,fun x hx p hp => hs ?_⟩
    exact Metric.mem_cthickening_of_dist_le p x _ _ hx (by rw [dist_eq_norm]; linarith only [hp])
  have h₂ (i j : Fin m) : ∃ r > (0:ℝ), i ≠ j → ∀ x ∈ tsupport ⇑(f i), ∀ y ∈ tsupport ⇑(f j), r ≤ ‖x - y‖ := by
    by_cases hij : i = j
    · exact ⟨1,one_pos,fun h => (h hij).elim⟩
    obtain ⟨r,hr,hs⟩ := Metric.exists_pos_forall_lt_edist (h.compact i).isCompact
      (isClosed_tsupport ⇑(f j)) (h.apart hij)
    refine ⟨r,NNReal.coe_pos.mpr hr,fun _ x hx y hy => ?_⟩
    have := hs x hx y hy
    rw [edist_nndist,ENNReal.coe_lt_coe] at this
    rw [← dist_eq_norm,← coe_nndist]
    exact NNReal.coe_le_coe.mpr this.le
  have h₃ (i : Fin m) : ∃ D : ℝ, ∀ x ∈ tsupport ⇑(f i), ‖x‖ ≤ D :=
    (h.compact i).isCompact.isBounded.exists_norm_le
  have h₄ (i j : Fin 3) : ∃ D : ℝ, ∀ x ∈ tsupport ⇑(P i j), ‖x‖ ≤ D :=
    (h.stream i j).isCompact.isBounded.exists_norm_le
  choose r₁ hr₁ hs₁ using h₁
  choose r₂ hr₂ hs₂ using h₂
  choose D₁ hD₁ using h₃
  choose D₂ hD₂ using h₄
  obtain ⟨r,hr,hr₁',hr₂'⟩ : ∃ r > (0:ℝ), (∀ i, r ≤ r₁ i) ∧ ∀ i j, r ≤ r₂ i j := by
    have e₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r ≤ r₁ i := eventually_all.mpr fun i =>
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hr₁ i))
    have e₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, r ≤ r₂ i j := eventually_all.mpr fun i =>
      eventually_all.mpr fun j => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hr₂ i j))
    obtain ⟨r,h,h',h''⟩ := (e₁.and (e₂.and self_mem_nhdsWithin)).exists
    exact ⟨r,h'',h,h'⟩
  let D := 1 + ∑ i, |D₁ i| + ∑ i, ∑ j, |D₂ i j|
  have hD₁' (i) : D₁ i ≤ D := by
    have := Finset.single_le_sum (f := fun i => |D₁ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h' : 0 ≤ ∑ i, ∑ j, |D₂ i j| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [le_abs_self (D₁ i),this,h']
  have hD₂' (i j) : D₂ i j < D := by
    have h₁ := Finset.single_le_sum (f := fun j => |D₂ i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (f := fun i => ∑ j, |D₂ i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h' : 0 ≤ ∑ i, |D₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [le_abs_self (D₂ i j),h₁,h₂,h']
  refine ⟨r,D,hr,?_,fun i j hij x hx y hy => (hr₂' i j).trans (hs₂ i j hij x hx y hy),
    fun i x hx p hp => hs₁ i x hx p (hp.trans (by linarith only [hr₁' i])),
    fun i x hx => (hD₁ i x hx).trans (hD₁' i),fun i j y hy => ?_⟩
  · have h₁ : 0 ≤ ∑ i, |D₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h₂ : 0 ≤ ∑ i, ∑ j, |D₂ i j| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [h₁,h₂]
  exact image_eq_zero_of_notMem_tsupport fun hm => (((hD₂ i j y hm).trans_lt (hD₂' i j)).trans_le hy).false

/-- The box which contains all windows and the stream. -/
def side (D : ℝ) (n : ℕ) : ℕ := ⌈(D+1)*n⌉₊

/-- The cells which keep a distance from the windows. -/
def roots (f : Fin m → RealTest) (r D : ℝ) (n : ℕ) : Finset Site :=
  (box (side D n)).filter fun a => ∀ i, ∀ x ∈ tsupport ⇑(f i), r < ‖x - position (mesh n) a‖

theorem strain_flat {x : Point 2} {w : Point 2}
    (h : Response.Flux.field (velocity P) =ᶠ[𝓝 x] fun _ => w) (i j : Fin 3) :
    strain (velocity P) x i j = 0 := by
  have hd (i j : Fin 3) : fderiv ℝ (velocity P i) x (Pi.single j 1) = 0 := by
    have he : ⇑(velocity P i) =ᶠ[𝓝 x] fun _ => w i := h.mono fun y hy => congrFun hy i
    rw [he.fderiv_eq,fderiv_const_apply,zero_apply]
  change (fderiv ℝ (velocity P j) x (Pi.single i 1) + fderiv ℝ (velocity P i) x (Pi.single j 1)) / 2 = 0
  rw [hd,hd,add_zero,zero_div]

theorem position_norm {n : ℕ} (hn : 0 < n) (a b : Site) :
    ‖position (mesh n) a - position (mesh n) b‖ = ‖a - b‖/n := by
  have h (a : Site) : position (mesh n) a = (n:ℝ)⁻¹ • Mesh.Grid.embed a := by
    rw [← mesh_val hn]
    rfl
  rw [h,h,← smul_sub,norm_smul,norm_inv,Real.norm_natCast,div_eq_inv_mul]
  refine congrArg _ (le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_))
  · have he : ((a i:ℝ) - b i) = (((a - b) i : ℤ) : ℝ) := by rw [Pi.sub_apply,Int.cast_sub]
    exact (congrArg norm he).trans_le ((Int.norm_cast_real _).trans_le (norm_le_pi_norm (a - b) i))
  have he : (((a - b) i : ℤ) : ℝ) = (a i:ℝ) - b i := by rw [Pi.sub_apply,Int.cast_sub]
  refine ((Int.norm_cast_real _).symm.trans (congrArg norm he)).trans_le ?_
  exact norm_le_pi_norm (Mesh.Grid.embed a - Mesh.Grid.embed b) i

theorem side_bounds {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) :
    0 < side D n ∧ D + 1 ≤ (side D n:ℝ)/n ∧ (side D n:ℝ)/n ≤ D + 2 := by
  have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hp : 0 < (D+1)*n := by positivity
  refine ⟨Nat.ceil_pos.mpr hp,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)]
  exact (Nat.ceil_lt_add_one hp.le).le.trans (by linarith only [hn'])

variable {r D : ℝ} (h : Room f v P r D)
include h

theorem Room.vanish {p : Point 2} (hp : D < ‖p‖) : Response.Flux.field (velocity P) =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  exact (Supported.velocity (A := P) h.support hy)

theorem Room.outside {n : ℕ} (hn : 0 < n) {s : ℝ} (hs₁ : 2*s ≤ r) (hs₂ : 2*s ≤ 1/2) {a : Site}
    (ha : a ∉ roots f r D n) :
    ∃ y, Flat (Response.Flux.field (velocity P)) (position (mesh n) a) (2*s) y := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hb : a ∈ box (side D n)
  · have : ¬∀ i, ∀ x ∈ tsupport ⇑(f i), r < ‖x - position (mesh n) a‖ := fun h' =>
      ha (Finset.mem_filter.mpr ⟨hb,h'⟩)
    push Not at this
    obtain ⟨i,x,hx,hd⟩ := this
    refine ⟨v i,fun p hp => h.flat i x hx p ?_⟩
    have := norm_sub_le_norm_sub_add_norm_sub p (position (mesh n) a) x
    rw [norm_sub_rev (position (mesh n) a) x] at this
    linarith only [this,hp,hd,hs₁]
  refine ⟨0,fun p hp => h.vanish ?_⟩
  have h₁ : (side D n:ℝ) < ‖a‖ := by
    by_contra hh
    exact hb (mem_box_norm.mpr (not_lt.mp hh))
  have h₂ : ‖position (mesh n) a‖ = ‖a‖/n := by
    have h₀ : position (mesh n) 0 = 0 := by ext; simp [position]
    simpa only [h₀,sub_zero] using position_norm hn a 0
  have h₃ : D + 1 < ‖a‖/n := (side_bounds h.size hn).2.1.trans_lt (div_lt_div_of_pos_right h₁ hn')
  have h₄ := norm_sub_norm_le (position (mesh n) a) p
  rw [norm_sub_rev,h₂] at h₄
  linarith only [h₃,h₄,hp,hs₂]

theorem Room.inactive {n : ℕ} (hn : 0 < n) {a : Site} (ha : a ∉ roots f r D n) (i j : Fin 3) :
    strain (velocity P) (position (mesh n) a) i j = 0 := by
  obtain ⟨y,hy⟩ := h.outside hn (s := 0) (by linarith only [h.radius]) (by norm_num) ha
  exact strain_flat (hy _ (by simp)) i j

omit h in
theorem smooth_bound (P : Potential) : ∃ K : ℝ, 0 < K ∧ ∀ i j q, q ≤ 4 → ∀ y,
    ‖iteratedFDeriv ℝ q (P i j) y‖ ≤ K := by
  have hb (i j : Fin 3) (q : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ y, ‖iteratedFDeriv ℝ q (P i j) y‖ ≤ C := by
    obtain ⟨C,hC,h⟩ := (P i j).decay 0 q
    exact ⟨C,hC,fun y => by simpa only [pow_zero,one_mul] using h y⟩
  choose C hC hb using hb
  refine ⟨∑ i, ∑ j, ∑ q ∈ Finset.range 5, C i j q,?_,fun i j q hq y => (hb i j q y).trans ?_⟩
  · exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => Finset.sum_pos (fun q _ => hC i j q)
      (by simp)) Finset.univ_nonempty) Finset.univ_nonempty
  have h₁ (i j : Fin 3) : 0 ≤ ∑ q ∈ Finset.range 5, C i j q := Finset.sum_nonneg fun q _ => (hC i j q).le
  refine (Finset.single_le_sum (f := fun q => C i j q) (fun q _ => (hC i j q).le)
    (Finset.mem_range.mpr (show q < 5 by omega))).trans ?_
  refine (Finset.single_le_sum (f := fun j => ∑ q ∈ Finset.range 5, C i j q)
    (fun j _ => h₁ i j) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, ∑ q ∈ Finset.range 5, C i j q)
    (fun i _ => Finset.sum_nonneg fun j _ => h₁ i j) (Finset.mem_univ i)

theorem Room.placed {α κ A K : ℝ} (hp : Parameters α κ)
    (hK : ∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (P i j) y‖ ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin m → Site, (∀ i, position (mesh n) (x i) ∈ tsupport ⇑(f i)) →
      Placed α κ A (min 1 (r/24)) K n (side D n) x v P (roots f r D n) := by
  have hw := (Response.Local.width_tendsto (reportScale_bound hp.alpha hp.kappa) A).const_mul 101
  rw [mul_zero] at hw
  filter_upwards [hw.eventually_le_const h.radius,hw.eventually_le_const (show (0:ℝ) < 25 by norm_num),
    eventually_gt_atTop 0] with n h₁ h₂ hn x hx
  have hr := h.radius
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let s := reportScale α κ n * depth A (reportScale α κ n)
  change 101 * s ≤ r at h₁
  change 101 * s ≤ 25 at h₂
  obtain ⟨hs,hs₁,_⟩ := side_bounds h.size hn
  have hρ : 24 * (⌊min 1 (r/24)*n⌋₊:ℝ) ≤ r*n := by
    have h₁ := Nat.floor_le (show 0 ≤ min 1 (r/24)*n by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 (r/24)) hn'.le
    linarith only [h₁,h₂]
  have hpos {a b : Site} (hd : r ≤ ‖position (mesh n) a - position (mesh n) b‖) :
      24 * (⌊min 1 (r/24)*n⌋₊:ℝ) ≤ ‖a - b‖ := by
    rw [position_norm hn,le_div_iff₀ hn'] at hd
    exact hρ.trans hd
  refine ⟨hs,⟨fun i p hp => h.flat i _ (hx i) p (hp.trans ?_),fun a ha i => ?_,
    fun a ha => h.outside hn (by linarith only [h₁,hr]) (by linarith only [h₂]) ha⟩,
    Finset.filter_subset _ _,fun i => ((h.marks i _ (hx i)).trans (by linarith only [h.size])).trans hs₁,
    fun i j y hy => h.support i j y (by linarith only [hs₁,hy]),⟨fun i j hij => hpos (h.apart i j hij _ (hx i) _ (hx j)),
      fun a ha i => ?_⟩,hK⟩
  · linarith only [h₁,hr]
  · exact h₁.trans_lt ((Finset.mem_filter.mp ha).2 i _ (hx i))
  refine hpos ?_
  rw [norm_sub_rev]
  exact ((Finset.mem_filter.mp ha).2 i _ (hx i)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
