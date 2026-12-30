module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Slope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The price of the difference of one magnetic field at two near points. The
lowest component of the field does not depend on the point, so the difference
gains one unit of energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (UnitRadius Band band_lowers band_lower flow)
open Planar.Stress.Multiple.Expansion (orthogonal_decay)
open Equator.Rigid (Measured Growth normalizedKernel normalized_twoPoint)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut cut_mem)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ}

/-- A vector with a decay of order `d` has no component below `d`. -/
theorem perp_of_decay (s : System Q Δ) {x : space Q Δ} {C d q : ℝ}
    (h : ∀ r, UnitRadius r → ‖flow (magneticExtension (normalizedKernel Q)) Δ r x‖ ≤ C * r^d) (hq : q < d)
    {z : space Q Δ} (hz : z ∈ Band (magneticExtension (normalizedKernel Q)) Δ q) : ⟪x,z⟫ = 0 := by
  let G := magneticExtension (normalizedKernel Q)
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  let _ : CompleteSpace ↥(Band G Δ q) := (Thermal.Infrared.Spin.closed_band hc hb q).completeSpace_coe
  let w := cut hc hb q x
  have hw : w ∈ Band G Δ q := cut_mem hc hb q x
  have h₁ (r : ℝ) (hr : UnitRadius r) : ‖w‖ ≤ C * r^(d-q) := by
    have h₂ := band_lower hc hb hw hr
    have h₃ : ‖flow G Δ r w‖ ≤ C * r^d := by
      rw [← cut_flow hc hb hr]
      exact (Thermal.Infrared.Energy.cut_norm hc hb q _).trans (h r hr)
    refine h₂.trans ((mul_le_mul_of_nonneg_left h₃ (Real.rpow_nonneg hr.1.le _)).trans (le_of_eq ?_))
    rw [sub_eq_add_neg,Real.rpow_add hr.1]
    ring
  have h₀ : w = 0 := by
    have hlim : Tendsto (fun r : ℝ => C * r^(d-q)) (𝓝[>] 0) (𝓝 0) := by
      have h₂ := ((Real.continuousAt_rpow_const 0 (d-q) (Or.inr (by linarith))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul C
      rwa [Real.zero_rpow (by linarith),mul_zero] at h₂
    refine norm_le_zero_iff.mp (ge_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact h₁ r ⟨hr.1,hr.2.le⟩
  have h₅ : ⟪x - w,z⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.sub_starProjection_mem_orthogonal (K := Band G Δ q) x z hz
  rwa [h₀,sub_zero] at h₅

/-- The base point of the unit frame. -/
def base : Point 2 := fun _ => unit/256

theorem base_free {i : Fin 3} {t : ℝ} (ht : t ∈ Set.Icc 0 (unit/256)) :
    base + t • axis i ∈ Inner (0 : Point 2) (unit/64) := by
  have hu := unit_pos
  have hc (j : Fin 3) : 0 ≤ (axis i : Point 2) j ∧ (axis i : Point 2) j ≤ 1 := by
    rw [axis,Pi.single_apply]
    split_ifs <;> norm_num
  have hv (j : Fin 3) : (base + t • axis i : Point 2) j = unit/256 + t * (axis i : Point 2) j := rfl
  have hb (j : Fin 3) : unit/256 ≤ (base + t • axis i : Point 2) j ∧
      (base + t • axis i : Point 2) j ≤ unit/128 := by
    have h₁ := mul_nonneg ht.1 (hc j).1
    have h₂ := mul_le_mul ht.2 (hc j).2 (hc j).1 (by positivity)
    rw [hv]
    constructor <;> linarith only [h₁,h₂]
  refine ⟨fun h => ?_,?_⟩
  · have := (hb 0).1
    rw [h] at this
    exact absurd this (not_le.mpr (by change (0:ℝ) < _; positivity))
  rw [sub_zero,radius,Real.sqrt_lt' (by positivity)]
  change ∑ j : Fin 3, (base + t • axis i : Point 2) j ^ 2 < _
  rw [Fin.sum_univ_three]
  have hs (j : Fin 3) : (base + t • axis i : Point 2) j ^ 2 ≤ (unit/128)^2 :=
    pow_le_pow_left₀ (by linarith only [(hb j).1,hu]) (hb j).2 2
  nlinarith only [hs 0,hs 1,hs 2,mul_pos hu hu]

theorem clean_leg (l : Fin 2) {x : Point 2} {V : Set (Point 2)} (hx : x ∈ V) :
    (MvPolynomial.X (l,x) : Table) ∈ Clean V := by
  have he : (MvPolynomial.X (l,x) : Table) = Table.word {(l,x)} := by rw [Table.word,Finset.prod_singleton]
  rw [he]
  exact clean_word (by simpa using hx) (by simp)

theorem push_leg (f : Point 2 → Point 2) (u : Point 2 → ℝ) (l : Fin 2) (x : Point 2) :
    push f u (MvPolynomial.X (l,x)) = u x • (MvPolynomial.X (l,f x) : Table) := by
  rw [push_X,MvPolynomial.smul_eq_C_mul]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}

/-- A small step of one field in the unit frame. -/
theorem spin_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) (hΔ : 0 ≤ Δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (l : Fin 2) (i : Fin 3), ∀ t ∈ Set.Icc 0 (unit/256), ∀ L : ℝ, 2 < L →
      Priced hν F p Q (slide i t (MvPolynomial.X (l,base)) - MvPolynomial.X (l,base)) L (M/L^(Δ+1/2)) := by
  have hu := unit_pos
  obtain ⟨_,hgrow⟩ := Growth.of_twist hν Current.bounded_twist
  have hU := normalized_twoPoint hν hS hp hQ (hgrow.unit hν hS hp hQ) hs
  have hbase : base ∈ Inner (0 : Point 2) (unit/64) := by
    have := base_free (i := 0) (t := 0) ⟨le_rfl,by positivity⟩
    rwa [zero_smul,add_zero] at this
  have hW (l : Fin 2) := clean_leg l hbase
  choose m hm hcommon using fun l => slide_common hν hS hp hw hQ hs (hW l)
  obtain ⟨A,hA,hleg⟩ := leg_moved hν hS hp hw hQ hU
  obtain ⟨C₂,hC₂,h₂⟩ := state_price hν
  obtain ⟨C₁,hC₁,h₁⟩ := rest_power hν (b := Δ+1/2) (by linarith)
  let N := m 0 + m 1
  have hN : 0 ≤ N := add_nonneg (hm 0) (hm 1)
  have hmN (l : Fin 2) : m l ≤ N := by
    unfold N
    fin_cases l
    · exact le_add_of_nonneg_right (hm 1)
    · exact le_add_of_nonneg_left (hm 0)
  refine ⟨C₁*(2*N + C₂*(2*N)),by positivity,fun l i t ht L hL => ?_⟩
  let W : Table := MvPolynomial.X (l,base)
  have hsmall : unit/64 ≤ unit := by linarith only [hu]
  have hone : unit/64 ≤ 1 := by unfold unit; norm_num
  have hV : Free (unit/256) (unit/64) i {base} := by
    rintro x rfl r hr
    exact base_free hr
  have hWV : W ∈ Clean {base} := clean_leg l rfl
  have h₀ := hcommon l i 0 le_rfl (by positivity)
  rw [slide_zero (hW l)] at h₀
  have ht' := hcommon l i t ht.1 (ht.2.trans (by linarith only [hu]))
  have hZ : slide i t W - W ∈ Clean (Inner 0 unit) := Submodule.sub_mem _
    (clean_slide hWV hV hsmall ht) (clean_mono (inner_mono hsmall) (hW l))
  have hmove := (moved_sub ht'.1 h₀.1).mono (show m l + m l ≤ 2*N by linarith only [hmN l])
  have hprice := (priced_sub ht'.2 h₀.2).mono (show m l + m l ≤ 2*N by linarith only [hmN l])
  have hnorm := h₂ hS hp hQ s (by positivity) hZ hmove
  -- the decay of one field
  have hdecay (r₀ : ℝ) (hr₀ : r₀ ∈ Set.Icc 0 (unit/256)) (r : ℝ) (hr : UnitRadius r) :
      ‖flow (magneticExtension (normalizedKernel Q)) Δ r
        (Table.state (normalizedKernel Q) Δ (slide i r₀ W))‖ ≤ C₂*((unit^Δ)⁻¹*A) * r^Δ := by
    let x := base + r₀ • axis i
    have hx : x ∈ Inner (0 : Point 2) (unit/64) := base_free hr₀
    have hsl : slide i r₀ W = MvPolynomial.X (l,x) := by
      change push _ _ _ = _
      rw [push_leg,one_smul]
    have hx₁ : MvPolynomial.X (l,x) ∈ Clean (Inner (0 : Point 2) 1) := clean_leg l (inner_mono hone hx)
    have hst : stretch Δ r (MvPolynomial.X (l,x)) = r^Δ • (MvPolynomial.X (l,r • x) : Table) := push_leg _ _ l x
    rw [hsl,← state_stretch s.geometry.conformal s.geometry.bounded hr hx₁,hst,map_smul,norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _),mul_comm (r^Δ)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.1.le _)
    have hrx : r • x ∈ Inner (0 : Point 2) (unit/64) := by
      refine ⟨smul_ne_zero hr.1.ne' hx.1,?_⟩
      have h₃ := hx.2
      rw [sub_zero] at h₃ ⊢
      rw [Planar.Stress.Geometry.radius_smul hr.1.le]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hr.2).trans_lt h₃
    have h₃ := (hleg l (r • x) 0 unit hu (hrx.2.le.trans (by linarith only [hu]))).smul (unit^Δ)⁻¹
    have hup : 0 < unit^Δ := Real.rpow_pos_of_pos hu _
    rw [inv_smul_smul₀ hup.ne',abs_of_pos (inv_pos.mpr hup)] at h₃
    exact h₂ hS hp hQ s (by positivity) (clean_leg l (inner_mono hsmall hrx)) h₃
  have hperp : Table.state (normalizedKernel Q) Δ (slide i t W - W) ∈
      (Band (magneticExtension (normalizedKernel Q)) Δ (Δ+1/2))ᗮ := by
    intro z hz
    obtain ⟨y,hy,hl⟩ := band_lowers s.geometry.conformal s.geometry.bounded hz i
    have hd (r : ℝ) (hr : r ∈ Set.Icc 0 (unit/256)) := by
      have h₃ := slide_deriv s hWV (fun x hx r hr => inner_mono hone (hV x hx r hr)) hl hr
      rwa [perp_of_decay s (hdecay r hr) (by linarith) hy] at h₃
    have hconst := constant_of_has_deriv_right_zero (a := 0) (b := unit/256)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt) t ht
    rw [slide_zero hWV] at hconst
    rw [real_inner_comm,map_sub,inner_sub_left,hconst,sub_self]
  have hfall : Falls Q Δ (Δ+1/2) 0 (C₂*(2*N)) (slide i t W - W) := fun r _ hr =>
    (orthogonal_decay s.geometry.conformal s.geometry.bounded (by linarith) hr hperp).trans
      (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hr.1.le _))
  exact h₁ hS hp hQ s (by positivity) (by positivity) le_rfl hZ hmove hprice hfall L hL
    (by rw [mul_zero]; exact zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
