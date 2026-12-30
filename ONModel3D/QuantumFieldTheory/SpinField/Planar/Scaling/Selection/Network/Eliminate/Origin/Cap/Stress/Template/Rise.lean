module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The difference of a table and its shift has no component below energy
four. For the entries of a conserved tensor the sum of the differences along
the first index has no component of energy four either. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius Space Band Eigen Lowers Primary lift flow band_lowers band_mono raised
  raised_lift exists_regular displacement displacement_zero transverse_bound dense_lift flow_lift lift_shrink P₀
  inner_lift_ext angles band_membership_gap)
open Stress.Multiple.Expansion (orthogonal_decay)
open Stress.Visible.Spin (Family Covariant)
open Equator.Rigid (normalizedKernel)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut cut_perp)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ p κ : ℝ} {W : Table} {V : Set (Point 2)} {i : Fin 3}

private theorem linear_of_deriv {f : ℝ → ℝ} {c : ℝ} (h : ∀ t ∈ Set.Icc 0 κ, HasDerivAt f c t) :
    ∀ t ∈ Set.Icc 0 κ, f t = f 0 + t*c := by
  intro t ht
  have hd (r : ℝ) (hr : r ∈ Set.Icc 0 κ) : HasDerivAt (fun r => f r - r*c) 0 r := by
    have := (h r hr).sub ((hasDerivAt_id r).mul_const c)
    rwa [one_mul,sub_self] at this
  have h₁ := constant_of_has_deriv_right_zero (f := fun r => f r - r*c) (a := 0) (b := κ)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt) t ht
  rw [zero_mul,sub_zero] at h₁
  linarith only [h₁]

theorem slide_zero (hW : W ∈ Clean V) (i : Fin 3) : slide i 0 W = W :=
  push_id hW (fun x _ => by simp) fun _ _ => rfl

section Levels

variable (s : System Q Δ) {v : space Q Δ} (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v)
    (hW : W ∈ Clean V) (hV : Free κ 1 i V)
    (hx : cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ W) = v)

include hW hx in
private theorem start {z : space Q Δ} (hz : z ∈ Band (magneticExtension (normalizedKernel Q)) Δ 3) :
    ⟪Table.state (normalizedKernel Q) Δ (slide i 0 W),z⟫ = ⟪v,z⟫ := by
  have h := cut_perp s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ W) z hz
  rw [hx,inner_sub_right,sub_eq_zero] at h
  rw [slide_zero hW,real_inner_comm,h,real_inner_comm]

include hv hW hV hx

/-- No energy below three appears. -/
theorem slide_low (n : ℕ) : ∀ {p : ℝ}, p < 3 → p < n → ∀ {z : space Q Δ},
    z ∈ Band (magneticExtension (normalizedKernel Q)) Δ p → ∀ t ∈ Set.Icc 0 κ,
      ⟪Table.state (normalizedKernel Q) Δ (slide i t W),z⟫ = 0 := by
  induction n with
  | zero =>
    intro p _ hp z hz t _
    rw [band_negative s hz (by simpa using hp),inner_zero_right]
  | succ n ih =>
    intro p hp hpn z hz t ht
    obtain ⟨y,hy,hl⟩ := band_lowers s.geometry.conformal s.geometry.bounded hz i
    have hd (r : ℝ) (hr : r ∈ Set.Icc 0 κ) := slide_deriv s hW hV hl hr
    have h₁ := linear_of_deriv (c := 0) (fun r hr => by
      have := hd r hr
      rwa [ih (by linarith) (by push_cast at hpn; linarith) hy r hr] at this) t ht
    rw [h₁,mul_zero,add_zero,start s hW hx (band_mono hp.le hz),eigen_perp s hv hz hp]

/-- The part of energy three does not change. -/
theorem slide_three {z : space Q Δ} (hz : z ∈ Band (magneticExtension (normalizedKernel Q)) Δ 3)
    {t : ℝ} (ht : t ∈ Set.Icc 0 κ) :
    ⟪Table.state (normalizedKernel Q) Δ (slide i t W),z⟫ = ⟪v,z⟫ := by
  obtain ⟨y,hy,hl⟩ := band_lowers s.geometry.conformal s.geometry.bounded hz i
  have h₁ := linear_of_deriv (c := 0) (fun r hr => by
    have := slide_deriv s hW hV hl hr
    rwa [slide_low s hv hW hV hx 3 (by norm_num) (by norm_num) hy r hr] at this) t ht
  rw [h₁,mul_zero,add_zero,start s hW hx hz]

/-- The part up to energy four is the derivative of the low part. -/
theorem slide_four {z y : space Q Δ} (hz : z ∈ Band (magneticExtension (normalizedKernel Q)) Δ 4)
    (hy : Lowers i z y) {t : ℝ} (ht : t ∈ Set.Icc 0 κ) :
    ⟪Table.state (normalizedKernel Q) Δ (slide i t W - W),z⟫ = t * ⟪v,y⟫ := by
  obtain ⟨y',hy',hl⟩ := band_lowers s.geometry.conformal s.geometry.bounded hz i
  have he : y = y' := hy.unique hl
  subst he
  have hy₃ : y ∈ Band (magneticExtension (normalizedKernel Q)) Δ 3 := band_mono (by norm_num) hy'
  have h₁ := linear_of_deriv (c := ⟪v,y⟫) (fun r hr => by
    have := slide_deriv s hW hV hl hr
    rwa [slide_three s hv hW hV hx hy₃ hr] at this) t ht
  rw [slide_zero hW] at h₁
  rw [map_sub,inner_sub_left,h₁]
  ring

theorem slide_perp {t : ℝ} (ht : t ∈ Set.Icc 0 κ) {q : ℝ} (hq : q < 4) :
    Table.state (normalizedKernel Q) Δ (slide i t W - W) ∈
      (Band (magneticExtension (normalizedKernel Q)) Δ q)ᗮ := by
  intro z hz
  obtain ⟨y,hy,hl⟩ := band_lowers s.geometry.conformal s.geometry.bounded hz i
  rw [real_inner_comm,slide_four s hv hW hV hx (band_mono hq.le hz) hl ht,
    eigen_perp s hv hy (by linarith),mul_zero]

theorem falls_slide {t : ℝ} (ht : t ∈ Set.Icc 0 κ) :
    Falls Q Δ 4 0 ‖Table.state (normalizedKernel Q) Δ (slide i t W - W)‖ (slide i t W - W) := by
  intro r _ hr
  let x := Table.state (normalizedKernel Q) Δ (slide i t W - W)
  have hc : Tendsto (fun q : ℝ => r^q * ‖x‖) (𝓝[<] 4) (𝓝 (r^(4:ℝ) * ‖x‖)) :=
    (((Real.continuous_const_rpow hr.1.ne').tendsto 4).mono_left nhdsWithin_le_nhds).mul_const _
  refine ge_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 4 by norm_num)] with q hq
  exact orthogonal_decay s.geometry.conformal s.geometry.bounded hq.1.le hr (slide_perp s hv hW hV hx ht hq.2)

end Levels

/-- Conservation tested on all vectors of finite energy. -/
theorem conserved_lower (s : System Q Δ) {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    (hT : Covariant (angles s.geometry.conformal s.geometry.bounded 3) T) (j : Fin 3) {z : space Q Δ}
    {y : Fin 3 → space Q Δ} (hy : ∀ i, Lowers i z (y i)) : ∑ i, ⟪(T i j).val,y i⟫ = 0 := by
  let G := magneticExtension (normalizedKernel Q)
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  obtain ⟨r,hr⟩ := exists_regular
  have h₁ (i : Fin 3) (x : space Q Δ) : ⟪z,raised G Δ hr.radius i x⟫ = ⟪y i,flow G Δ r x⟫ := by
    refine (dense_lift G Δ).induction_on (p := fun x => ⟪z,raised G Δ hr.radius i x⟫ = ⟪y i,flow G Δ r x⟫) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun q => ?_
    rw [raised_lift hc hb (transverse_bound hc hb) hr,← hy i,flow_lift hc hb hr.radius,lift_shrink]
  have h₂ := congrArg (fun u => ⟪z,u⟫) (displacement_zero hc hb hT hr j)
  have h₃ (i : Fin 3) : flow G Δ r (T i j).val = r^(3:ℝ) • (T i j).val := (T i j).property.1 r hr.radius
  simp only [displacement,inner_add_right,inner_zero_right] at h₂
  rw [h₁ 0,h₁ 1,h₁ 2,h₃,h₃,h₃,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,← mul_add,
    ← mul_add] at h₂
  have h₄ := (mul_eq_zero.mp h₂).resolve_left (Real.rpow_pos_of_pos hr.radius.1 _).ne'
  rw [Fin.sum_univ_three,real_inner_comm,real_inner_comm (y 1),real_inner_comm (y 2)]
  exact h₄

/-- The divergence of the tables starts above energy four. -/
theorem falls_divergence (s : System Q Δ) : ∃ δ : ℝ, 0 < δ ∧ ∀ {κ : ℝ}
    {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    (_ : Covariant (angles s.geometry.conformal s.geometry.bounded 3) T) (j : Fin 3) {V : Set (Point 2)}
    {W : Fin 3 → Table}, (∀ i, W i ∈ Clean V) → (∀ i, Free κ 1 i V) →
      (∀ i, cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ (W i)) = (T i j).val) →
        ∀ t ∈ Set.Icc 0 κ, Falls Q Δ (4+δ) 0 ‖Table.state (normalizedKernel Q) Δ (∑ i, (slide i t (W i) - W i))‖
          (∑ i, (slide i t (W i) - W i)) := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  obtain ⟨δ,hδ,_,hgap⟩ := band_membership_gap hc hb (by norm_num : (4:ℝ) < 5) (s.finite 5)
  refine ⟨δ,hδ,?_⟩
  intro κ T hT j V W hW hV hx t ht r _ hr
  refine orthogonal_decay hc hb (by linarith) hr ?_
  intro z hz
  have hz₄ := hgap (4+δ) le_rfl hz
  choose y hy hl using fun i => band_lowers hc hb hz₄ i
  rw [real_inner_comm,map_sum,sum_inner]
  have h₁ (i : Fin 3) := slide_four s (T i j).property.1 (hW i) (hV i) (hx i) hz₄ (hl i) ht
  simp only [h₁,← Finset.mul_sum]
  rw [conserved_lower s hT j hl,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
