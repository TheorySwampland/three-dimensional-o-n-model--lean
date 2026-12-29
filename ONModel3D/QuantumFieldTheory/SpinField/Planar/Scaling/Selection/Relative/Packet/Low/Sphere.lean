module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Level
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read a truncated potential on the sphere of its own box. After
the natural scaling the reading tends in norm to the leading
vector. Smaller energies vanish and all larger ones are damped. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Reference Meet.Reading Filter Finset
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Low
open Letter.Packet.Field.Plane (partialSum partial_local)
open Annulus.Symmetry (fixed fixedEigen fixedEigen_finite mem_eigen)
open Stress.Insertion.Radial (Lowest UnitRadius flow flow_symm band_mono)
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)
open Annulus.Symmetry (sector sector_finite action_starProjection)
open Meet.Reading.Orbit renaming weight → layerWeight
open LocalTest (regular)
open NonGaussian (betaChi)
open scoped RealInnerProductSpace Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z w : space Q Δ}

private theorem detect {ι : Type} [Fintype ι] (w : ι → space Q Δ)
    (h : ∀ x ∈ fixed v.system v.orthogonal, (∀ i, ⟪x,w i⟫ = 0) → x ∈ (band Q Δ)ᗮ)
    {y : ℕ → space Q Δ} (hy : ∀ n, y n ∈ sector v.system v.orthogonal 3)
    (ht : ∀ i, Tendsto (fun n => ⟪y n,w i⟫) atTop (𝓝 0)) : Tendsto y atTop (𝓝 0) := by
  let V := sector v.system v.orthogonal 3
  let : FiniteDimensional ℝ V := sector_finite ..
  let R : V →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => ⟪x.val,w i⟫
      map_add' := fun x y => funext fun i => inner_add_left _ _ _
      map_smul' := fun t x => funext fun i => real_inner_smul_left _ _ _ }
  have hi : Function.Injective R := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
    exact Subtype.ext (inner_self_eq_zero.mp ((band Q Δ).inner_left_of_mem_orthogonal
      x.property.1 (h x.val x.property.2 (fun i => congrFun hx i))))
  obtain ⟨K,hK,hb⟩ := R.injective_iff_antilipschitz.mp hi
  have hR : Tendsto (fun n => R ⟨y n,hy n⟩) atTop (𝓝 0) := tendsto_pi_nhds.mpr ht
  refine squeeze_zero_norm (fun n => ?_) (by simpa only [norm_zero,mul_zero] using hR.norm.const_mul (K:ℝ))
  have h₁ := hb.le_mul_dist (⟨y n,hy n⟩ : V) 0
  rwa [dist_zero_right,map_zero,dist_zero_right] at h₁

theorem ball_top : Tendsto (fun N : ℕ => (Model.ball N).val) atTop atTop := by
  refine tendsto_atTop_mono (fun N => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  change (N:ℝ) ≤ 2*((N:ℝ)+1)
  linarith only [Nat.cast_nonneg (α := ℝ) N]

theorem ball_one (N : ℕ) : 1 ≤ (Model.ball N).val := by
  change (1:ℝ) ≤ 2*((N:ℝ)+1)
  linarith only [Nat.cast_nonneg (α := ℝ) N]

private theorem rest (g : ℕ → ℝ) (hs : Summable fun n => layerWeight 4 n * ‖g n‖)
    (hz : HasSum g 0) :
    ∃ C ≥ (0:ℝ), ∀ N : ℕ, |∑ n ∈ range (N+1), g n| ≤ C / ((N:ℝ)+1)^4 := by
  have h₀ (n) : 0 ≤ layerWeight 4 n * ‖g n‖ :=
    mul_nonneg (zero_le_one.trans (Orbit.weight_one 4 n)) (norm_nonneg _)
  have h₁ : Summable (fun n => ‖g n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => le_mul_of_one_le_left (norm_nonneg _) (Orbit.weight_one 4 n)) hs
  refine ⟨∑' n, layerWeight 4 n * ‖g n‖,tsum_nonneg h₀,fun N => ?_⟩
  have h₂ := (summable_nat_add_iff (N+1)).mpr h₁
  have h₃ := (summable_nat_add_iff (N+1)).mpr hs
  have he := hz.summable.sum_add_tsum_nat_add (N+1)
  rw [hz.tsum_eq] at he
  rw [eq_neg_of_add_eq_zero_left he,abs_neg,le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm h₂) (by positivity)).trans ?_
  rw [← tsum_mul_left]
  refine (Summable.tsum_le_tsum (fun n => ?_) (h₂.mul_left _) h₃).trans ?_
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  rw [← hs.sum_add_tsum_nat_add (N+1)]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => h₀ n)

theorem Leading.coordinate (h : Leading v x d z) {t : ℝ} (h₀ : 0 ≤ t)
    (hw : w ∈ fixedEigen v.system v.orthogonal t) (a : Observation v t w)
    {f : ∀ N : ℕ, (↥(box N) → A) → ℝ}
    (hf : ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N)) :
    Tendsto (fun N => (Model.ball N).val^d * ⟪(v.cylinder (f N)).read v.system,w⟫)
      atTop (𝓝 ⟪z,w⟫) := by
  have hb (N : ℕ) : 0 < (Model.ball N).val := (Model.ball N).property
  have hs (N : ℕ) : (Model.ball N).val^d * ⟪(v.cylinder (f N)).read v.system,w⟫ =
      (Model.ball N).val^(d-t) *
        ((Model.ball N).val^t * ⟪(v.cylinder (f N)).read v.system,w⟫) := by
    rw [← mul_assoc,← Real.rpow_add (hb N),sub_add_cancel]
  rcases lt_trichotomy t d with ht|rfl|ht
  · rw [apart v.system ht.ne' (mem_eigen.mp h.mode.1) (mem_eigen.mp hw.1)]
    have hz := a.controlled.read_sum x
    rw [h.below ht hw a] at hz
    obtain ⟨C,hC,hc⟩ := rest _ (a.controlled.piece x 4) hz
    have hl : Tendsto (fun N : ℕ => 8*C/((N:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun N => ?_) hl
    have he : (Model.ball N).val^t * ⟪(v.cylinder (f N)).read v.system,w⟫ =
        ∑ n ∈ range (N+1), a.read (piece x n) := by
      rw [← a.local_read (hf N)]
      exact map_sum a.read _ _
    have hr : (Model.ball N).val^(d-t) ≤ (2*((N:ℝ)+1))^3 := by
      refine (Real.rpow_le_rpow_of_exponent_le (ball_one N)
        (show d-t ≤ ((3:ℕ):ℝ) by push_cast; linarith only [h.low,h₀])).trans_eq ?_
      rw [Real.rpow_natCast]
      rfl
    rw [hs,he,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (hb N) _)]
    refine (mul_le_mul hr (hc N) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring
  · rw [← h.read hw a]
    exact approach a x hf
  rw [apart v.system ht.ne (mem_eigen.mp h.mode.1) (mem_eigen.mp hw.1)]
  have hl := (tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp ball_top
  simp_rw [hs]
  simpa only [Function.comp_def,neg_sub,zero_mul] using hl.mul (approach a x hf)

theorem Leading.fixed_read (h : Leading v x d z) (N : ℕ) {f : (↥(box N) → A) → ℝ}
    (hf : (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) f) :
    (v.cylinder f).read v.system ∈ fixed v.system v.orthogonal := by
  choose y hy using fun n => v.U.slice_mem v.estimates n ⟨x,h.symmetric⟩
  refine invariant v f (x := ∑ n ∈ range (N+1), y n) ?_
  rw [← hf]
  simp only [map_sum,Submodule.coe_sum,hy,partialSum]
  rfl

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem Leading.low_sharp (h : Leading v x d z) (he : Outer v)
    {f : ∀ N : ℕ, (↥(box N) → A) → ℝ}
    (hf : ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N)) :
    let _ := v.system.finite 3
    Tendsto (fun N => (Model.ball N).val^d •
      (band Q Δ).starProjection ((v.cylinder (f N)).read v.system)) atTop (𝓝 z) := by
  intro
  let P := (band Q Δ).starProjection
  let X (N : ℕ) := (v.cylinder (f N)).read v.system
  have hP (N : ℕ) : P (X N) ∈ sector v.system v.orthogonal 3 := by
    refine ⟨(band Q Δ).starProjection_apply_mem _,fun g => ?_⟩
    have hh := action_starProjection v.system v.orthogonal 3 g (X N)
    rw [show Annulus.Symmetry.action v.system v.orthogonal g (X N) = X N from
      h.fixed_read N (hf N) g] at hh
    exact hh
  have hz : z ∈ sector v.system v.orthogonal 3 :=
    ⟨band_mono h.low (mem_eigen.mp h.mode.1).band,h.mode.2⟩
  obtain ⟨k,l,a,b,t,ha,_,hb,hc⟩ := basis v.system v.orthogonal
  have hw : ∀ j : Fin k ⊕ Fin l, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 3 ∧
      Sum.elim a b j ∈ fixedEigen v.system v.orthogonal t := by
    rintro (i|i)
    · exact ⟨3,by norm_num,le_rfl,ha i⟩
    exact ⟨_,(hb i).1,(hb i).2.1.le,(hb i).2.2⟩
  have h₁ : Tendsto (fun N => (Model.ball N).val^d • P (X N) - z) atTop (𝓝 0) := by
    refine detect (v := v) (Sum.elim a b)
      (fun y hy ht => hc y hy (fun i => ht (.inl i)) (fun i => ht (.inr i)))
      (fun N => Submodule.sub_mem _ (Submodule.smul_mem _ _ (hP N)) hz) fun j => ?_
    obtain ⟨t,h₀,ht,hj⟩ := hw j
    obtain ⟨o⟩ := he.observe ht hj
    have hh := (h.coordinate h₀ hj o hf).sub_const ⟪z,Sum.elim a b j⟫
    rw [sub_self] at hh
    refine hh.congr fun N => ?_
    have hp := (band Q Δ).inner_left_of_mem_orthogonal
      (band_mono ht (mem_eigen.mp hj.1).band)
      ((band Q Δ).sub_starProjection_mem_orthogonal (X N))
    rw [inner_sub_left,sub_eq_zero] at hp
    rw [inner_sub_left,real_inner_smul_left,← hp]
  have h₂ := h₁.add_const z
  rw [zero_add] at h₂
  exact h₂.congr fun N => sub_add_cancel _ _

theorem Leading.sharp (h : Leading v x d z) (hd : d < 3) (he : Outer v)
    {f : ∀ N : ℕ, (↥(box N) → A) → ℝ}
    (hf : ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N)) :
    Tendsto (fun N => (Model.ball N).val^d • (v.cylinder (f N)).read v.system)
      atTop (𝓝 z) := by
  let := v.system.finite 3
  let P := (band Q Δ).starProjection
  let X (N : ℕ) := (v.cylinder (f N)).read v.system
  have h₁ := h.low_sharp he hf
  have h₂ : Tendsto (fun N => (Model.ball N).val^d • (X N - P (X N))) atTop (𝓝 0) := by
    obtain ⟨C,hC,hh⟩ := Setup.high_bound (v := v) x
    have hl := ((tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp ball_top).const_mul (8*C)
    rw [mul_zero] at hl
    refine squeeze_zero_norm (fun N => ?_) hl
    have hb : 0 < (Model.ball N).val := (Model.ball N).property
    have hn := hh N (f N) (by rw [← hf N,partialSum,Submodule.coe_sum])
    have he : (Model.ball N).val^(3:ℝ) = 8*((N:ℝ)+1)^3 := by
      rw [Real.rpow_ofNat]
      change (2*((N:ℝ)+1))^3 = _
      ring
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hb.le _),Function.comp_apply,neg_sub,
      sub_eq_add_neg d,Real.rpow_add hb,Real.rpow_neg hb.le,he]
    have hq : ‖X N - P (X N)‖ ≤ C/((N:ℝ)+1)^3 := (le_div_iff₀' (by positivity)).mpr hn
    refine (mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hb.le _)).trans_eq ?_
    field_simp
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  refine h₃.congr fun N => ?_
  rw [smul_sub]
  exact add_sub_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
