module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Top
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An invariant potential without readings up to energy three. The
reading of its part in a box decays faster than the third power of the
size of the box. The constant depends on the model and the rate at which
the layers of the potential decay. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Critical Reference Meet.Reading Filter Finset
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet Letter.Packet.Field Letter.Packet.Field.Low
open Letter.Packet.Low (ball_one)
open Letter.Packet.Field.Plane (partialSum price price_nonneg)
open Annulus.Symmetry (fixed fixedEigen mem_eigen sector sector_finite action_starProjection)
open Stress.Insertion.Radial (UnitRadius flow flow_symm band_mono band_invariant)
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)
open Meet.Restart.Layer (slice_summable)
open LocalTest (regular)
open NonGaussian (betaChi)
open scoped RealInnerProductSpace Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {w : space Q Δ}

/-- An invariant centred potential which no low energy sees. -/
structure Silent (v : Model Q Δ m A) (x : regular v.fixed) : Prop where
  symmetric : x ∈ v.U.Sym v.fixed
  zero : ∀ {d : ℝ} {w : space Q Δ}, d ≤ 3 → w ∈ fixedEigen v.system v.orthogonal d →
    ∀ a : Observation v d w, a.read x = 0

/-- The part of a weighted sum after the first N+1 terms. -/
theorem late_sum {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {j k : ℕ}
    (hs : Summable fun n => Orbit.weight (j+k) n * b n) (N : ℕ) :
    Summable (fun n => Orbit.weight j n * b n) ∧
      ∑' n, Orbit.weight j (n+(N+1)) * b (n+(N+1)) ≤
        (∑' n, Orbit.weight (j+k) n * b n) / ((N:ℝ)+1)^k := by
  have hw (i n : ℕ) : 0 ≤ Orbit.weight i n * b n :=
    mul_nonneg (zero_le_one.trans (Orbit.weight_one i n)) (hb n)
  have h₁ : Summable (fun n => Orbit.weight j n * b n) := by
    refine Summable.of_nonneg_of_le (hw j) (fun n => mul_le_mul_of_nonneg_right ?_ (hb n)) hs
    unfold Orbit.weight
    exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (Nat.le_add_right j k)
  refine ⟨h₁,?_⟩
  have h₂ := (summable_nat_add_iff (N+1)).mpr h₁
  have h₃ := (summable_nat_add_iff (N+1)).mpr hs
  rw [le_div_iff₀' (by positivity),← tsum_mul_left]
  refine ((h₂.mul_left _).tsum_le_tsum (fun n => ?_) h₃).trans ?_
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hb _)
    have h₄ : ((N:ℝ)+1)^k ≤ (((n+(N+1) : ℕ):ℝ)+1)^k :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n]) k
    unfold Orbit.weight
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left h₄ (by positivity)
  rw [← hs.sum_add_tsum_nat_add (N+1)]
  exact le_add_of_nonneg_left (sum_nonneg fun n _ => hw _ n)

private theorem piece_read (a : Observation v d w) (x : regular v.fixed) (n : ℕ) :
    |a.read (piece x n)| ≤ a.cost * (Orbit.weight 3 n * ‖(piece x n).val‖) := by
  obtain ⟨f,hf⟩ := v.representative _ (piece_local x n)
  refine le_of_tendsto (a.tendsto (piece x n)).abs (.of_forall fun k => ?_)
  rw [hf]
  exact a.bound f k

/-- One low reading of the part in a box. -/
private theorem coordinate (h : Silent v x) (hd₀ : 0 ≤ d) (hd : d ≤ 3)
    (hw : w ∈ fixedEigen v.system v.orthogonal d) (a : Observation v d w) {N : ℕ}
    {f : (↥(box N) → A) → ℝ}
    (hf : (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) f) :
    |⟪(v.cylinder f).read v.system,w⟫| ≤ a.cost * (price v x 8 / ((N:ℝ)+1)^5) := by
  let g (n : ℕ) := a.read (piece x n)
  have hg := a.controlled.read_sum x
  rw [h.zero hd hw a] at hg
  have h₁ := hg.summable.sum_add_tsum_nat_add (N+1)
  rw [hg.tsum_eq] at h₁
  have h₂ : (Model.ball N).val^d * ⟪(v.cylinder f).read v.system,w⟫ = ∑ n ∈ range (N+1), g n := by
    rw [← a.local_read hf]
    exact map_sum a.read _ _
  have h₃ : |⟪(v.cylinder f).read v.system,w⟫| ≤ |∑ n ∈ range (N+1), g n| := by
    rw [← h₂,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (Model.ball N).property d)]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (ball_one N) hd₀)
  obtain ⟨h₄,h₅⟩ := late_sum (fun n => norm_nonneg (piece x n).val) (j := 3) (k := 5)
    (slice_summable v.fixed x 8) N
  have h₆ := ((summable_nat_add_iff (N+1)).mpr h₄).mul_left a.cost
  refine h₃.trans ?_
  rw [eq_neg_of_add_eq_zero_left h₁,abs_neg]
  have h₇ : ‖∑' n, g (n+(N+1))‖ ≤ ∑' n, a.cost * (Orbit.weight 3 (n+(N+1)) * ‖(piece x (n+(N+1))).val‖) :=
    tsum_of_norm_bounded h₆.hasSum fun n => piece_read a x _
  refine h₇.trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h₅ a.cost_nonneg

private theorem detect {ι : Type} [Fintype ι] (w : ι → space Q Δ)
    (h : ∀ x ∈ fixed v.system v.orthogonal, (∀ i, ⟪x,w i⟫ = 0) → x ∈ (band Q Δ)ᗮ) :
    ∃ K ≥ (0:ℝ), ∀ y ∈ sector v.system v.orthogonal 3, ∀ B, 0 ≤ B → (∀ i, |⟪y,w i⟫| ≤ B) → ‖y‖ ≤ K*B := by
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
  refine ⟨K,K.coe_nonneg,fun y hy B hB hh => ?_⟩
  have h₁ := hb.le_mul_dist (⟨y,hy⟩ : V) 0
  rw [dist_zero_right,map_zero,dist_zero_right] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hB).mpr hh) K.coe_nonneg)

private theorem high_flow (s : Radial.System Q Δ) {α t : ℝ} (hα : 0 ≤ α) (hg : Annulus.Gap s α)
    (ht : UnitRadius t) (x : space Q Δ) :
    let _ := s.finite 3
    let P := (band Q Δ).starProjection
    let T := flow (magneticExtension (normalizedKernel Q)) Δ t
    ‖T x - P (T x)‖ ≤ t^α * ‖x‖ := by
  intro _ P T
  have he : P (T x) = T (P x) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (band_invariant s.geometry.conformal s.geometry.bounded ht 3 _
        ((band Q Δ).starProjection_apply_mem x)) ?_
    intro w hw
    unfold T
    rw [← map_sub,flow_symm s.geometry.conformal s.geometry.bounded ht]
    exact (band Q Δ).starProjection_inner_eq_zero _ _
      (band_invariant s.geometry.conformal s.geometry.bounded ht 3 _ hw)
  have hnorm : ‖x - P x‖ ≤ ‖x‖ := by
    simpa only [P,Submodule.starProjection_orthogonal_val] using
      ((band Q Δ)ᗮ).norm_starProjection_apply_le x
  rw [he,← map_sub]
  have hm : x - P x ∈ (Stress.Insertion.Radial.Band (magneticExtension (normalizedKernel Q)) Δ α)ᗮ := by
    rw [hg.2]
    exact (band Q Δ).sub_starProjection_mem_orthogonal x
  exact (Stress.Multiple.Expansion.orthogonal_decay s.geometry.conformal s.geometry.bounded
    hα ht hm).trans (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg ht.1.le _))

private theorem high_part {α : ℝ} (hα : 3 < α) (hα' : α ≤ 4) (hg : Annulus.Gap v.system α)
    (x : regular v.fixed) {N : ℕ} {f : (↥(box N) → A) → ℝ}
    (hf : (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) f) :
    let _ := v.system.finite 3
    let X := (v.cylinder f).read v.system
    ‖X - (band Q Δ).starProjection X‖ ≤ price v x 8 * ((N:ℝ)+1)^(-α) := by
  intro
  let g (n : ℕ) := Orbit.weight 8 n * ‖(piece x n).val‖
  have hs : Summable g := slice_summable v.fixed x 8
  have h₀ (n) : 0 ≤ g n := mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (norm_nonneg _)
  choose a ha using fun n => v.representative (piece x n) (piece_local x n)
  let P := (band Q Δ).starProjection
  have hN : (0:ℝ) < (N:ℝ)+1 := by positivity
  change ‖(v.cylinder f).read v.system - P ((v.cylinder f).read v.system)‖ ≤ _
  rw [enlarge v x f (by rw [← hf,partialSum,Submodule.coe_sum]) a ha,map_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [price,← tsum_mul_right]
  refine (sum_le_sum fun n hn => ?_).trans ((hs.mul_right _).sum_le_tsum (range (N+1)) fun n _ =>
    mul_nonneg (h₀ n) (Real.rpow_nonneg hN.le _))
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast Finset.mem_range_succ_iff.mp hn
  have hq : (Model.ball n).val/(Model.ball N).val = ((n:ℝ)+1)/((N:ℝ)+1) := by
    change 2*((n:ℝ)+1)/(2*((N:ℝ)+1)) = _
    field_simp
  have ht : UnitRadius ((Model.ball n).val/(Model.ball N).val) := by
    rw [hq]
    exact ⟨by positivity,(div_le_one hN).mpr (by linarith only [hn'])⟩
  have hv : ‖(v.cylinder (a n)).read v.system‖ ≤ ‖(piece x n).val‖ :=
    (cylinder_bound (v := v) (a n)).trans_eq (congrArg norm (ha n).symm)
  refine (high_flow v.system (by linarith only [hα]) hg ht _).trans ?_
  rw [hq,Real.div_rpow (by positivity) hN.le,Real.rpow_neg hN.le,div_eq_mul_inv]
  have h₁ : ((n:ℝ)+1)^α ≤ Orbit.weight 8 n := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) n])
      (show α ≤ ((8:ℕ):ℝ) by push_cast; linarith only [hα'])).trans_eq ?_
    rw [Real.rpow_natCast]
    rfl
  have h₂ : 0 ≤ (((N:ℝ)+1)^α)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hN.le _)
  calc
    _ = (((n:ℝ)+1)^α * ‖(v.cylinder (a n)).read v.system‖) * (((N:ℝ)+1)^α)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h₁ hv (norm_nonneg _)
      (zero_le_one.trans (Orbit.weight_one ..))) h₂

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem Silent.fixed_read (h : Silent v x) {N : ℕ} {f : (↥(box N) → A) → ℝ}
    (hf : (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) f) :
    (v.cylinder f).read v.system ∈ fixed v.system v.orthogonal := by
  choose y hy using fun n => v.U.slice_mem v.estimates n ⟨x,h.symmetric⟩
  refine invariant v f (x := ∑ n ∈ range (N+1), y n) ?_
  rw [← hf]
  simp only [map_sum,Submodule.coe_sum,hy,partialSum]
  rfl

/-- The rate α and the constant do not depend on the potential. -/
theorem silent_read (v : Model Q Δ m A) (he : Outer v) :
    ∃ α : ℝ, 3 < α ∧ α ≤ 4 ∧ ∃ C ≥ (0:ℝ), ∀ x : regular v.fixed, Silent v x →
      ∀ (N : ℕ) (f : (↥(box N) → A) → ℝ),
        (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) f →
        ‖(v.cylinder f).read v.system‖ ≤ C * price v x 8 * ((N:ℝ)+1)^(-α) := by
  let := v.system.finite 3
  obtain ⟨α,hα,hα',hb⟩ := Stress.Insertion.Radial.band_gap v.system.geometry.conformal
    v.system.geometry.bounded (by norm_num : (3:ℝ) < 4) (v.system.finite 4)
  obtain ⟨k,l,a,b,t,ha,_,hb',hc⟩ := basis v.system v.orthogonal
  have hw : ∀ j : Fin k ⊕ Fin l, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 3 ∧
      Sum.elim a b j ∈ fixedEigen v.system v.orthogonal t := by
    rintro (i|i)
    · exact ⟨3,by norm_num,le_rfl,ha i⟩
    exact ⟨_,(hb' i).1,(hb' i).2.1.le,(hb' i).2.2⟩
  choose t h₀ h₃ hj using hw
  have o := fun j => (he.observe (h₃ j) (hj j)).some
  obtain ⟨K,hK,hd⟩ := detect (v := v) (Sum.elim a b)
    fun y hy ht => hc y hy (fun i => ht (.inl i)) (fun i => ht (.inr i))
  let D := ∑ j, (o j).cost
  have hD : 0 ≤ D := sum_nonneg fun j _ => (o j).cost_nonneg
  refine ⟨α,hα,hα',K*D+1,by positivity,fun x hx N f hf => ?_⟩
  let X := (v.cylinder f).read v.system
  let P := (band Q Δ).starProjection
  have hN : (1:ℝ) ≤ (N:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hpr := price_nonneg v x 8
  have hP : P X ∈ sector v.system v.orthogonal 3 := by
    refine ⟨(band Q Δ).starProjection_apply_mem _,fun g => ?_⟩
    have hh := action_starProjection v.system v.orthogonal 3 g X
    rw [show Annulus.Symmetry.action v.system v.orthogonal g X = X from hx.fixed_read hf g] at hh
    exact hh
  have hr : 1/((N:ℝ)+1)^5 ≤ ((N:ℝ)+1)^(-α) := by
    rw [one_div,Real.rpow_neg (by positivity)]
    refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
    refine (Real.rpow_le_rpow_of_exponent_le hN
      (show α ≤ ((5:ℕ):ℝ) by push_cast; linarith only [hα'])).trans_eq (Real.rpow_natCast _ _)
  have h₁ : ‖P X‖ ≤ K*(D*(price v x 8 * ((N:ℝ)+1)^(-α))) := by
    refine hd _ hP _ (by positivity) fun j => ?_
    have hp := (band Q Δ).inner_left_of_mem_orthogonal
      (band_mono (h₃ j) (mem_eigen.mp (hj j).1).band)
      ((band Q Δ).sub_starProjection_mem_orthogonal X)
    rw [inner_sub_left,sub_eq_zero] at hp
    rw [← hp]
    refine (coordinate hx (h₀ j) (h₃ j) (hj j) (o j) hf).trans ?_
    refine mul_le_mul (single_le_sum (fun i _ => (o i).cost_nonneg) (mem_univ j)) ?_ (by positivity) hD
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hr hpr
  have h₂ : ‖X - P X‖ ≤ price v x 8 * ((N:ℝ)+1)^(-α) := high_part hα hα' ⟨hα,hb⟩ x hf
  have h₄ : ‖X‖ ≤ ‖X - P X‖ + ‖P X‖ := by
    simpa only [sub_add_cancel] using norm_add_le (X - P X) (P X)
  refine h₄.trans ((add_le_add h₂ h₁).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
