module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Spin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The limit functional of an input is continuous in the points of a table.
The difference of a field at two near points has a small price in any fixed
box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured Growth normalizedKernel normalized_twoPoint)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {Q : FieldLaw 2} {Δ R₀ K : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily}
    {p : RealTest}

theorem place_leg (v : Point 2) (l : Fin 2) (x : Point 2) :
    place v (MvPolynomial.X (l,x)) = (MvPolynomial.X (l,x + v) : Table) := by
  rw [place,push_leg,one_smul]

/-- One step along an axis in a box of fixed size. -/
theorem spin_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) (hΔ : 0 ≤ Δ) {L : ℝ}
    (hL : 0 < L) : ∃ M h₀ : ℝ, 0 ≤ M ∧ 0 < h₀ ∧ ∀ (l : Fin 2) (i : Fin 3) (v : Point 2) (r : ℝ), ‖v‖ ≤ L/8 →
      |r| ≤ h₀ → Priced hν F p Q (MvPolynomial.X (l,v + r • axis i) - MvPolynomial.X (l,v)) L (M*|r|^(1/2:ℝ)) := by
  have hu := unit_pos
  have hu₁ : unit < 1 := by unfold unit; norm_num
  obtain ⟨_,hgrow⟩ := Growth.of_twist hν Current.bounded_twist
  have hU := normalized_twoPoint hν hS hp hQ (hgrow.unit hν hS hp hQ) hs
  obtain ⟨M,hM,h₁⟩ := spin_unit hν hS hp hw hQ hs s hΔ
  obtain ⟨C,hC,h₂⟩ := product hν
  let κ := unit/256
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₁ : κ < 1 := by unfold κ; linarith only [hu,hu₁]
  let D := C * (M * κ⁻¹^(1/2:ℝ) / (L/8)^(Δ+1/2))
  have hD : 0 ≤ D := by unfold D; positivity
  have haxis (i : Fin 3) : ‖(axis i : Point 2)‖ = 1 := by rw [axis,Pi.norm_single,norm_one]
  have hbase : ‖base‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    change ‖unit/256‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity)]
    linarith only [hu,hu₁]
  -- a positive step
  have hpos (l : Fin 2) (i : Fin 3) (v : Point 2) (r : ℝ) (hv : ‖v‖ ≤ L/4) (hr₀ : 0 < r) (hr : r ≤ κ*L/64) :
      Priced hν F p Q (MvPolynomial.X (l,v + r • axis i) - MvPolynomial.X (l,v)) L (D*r^(1/2:ℝ)) := by
    let e := r/κ
    have he : 0 < e := div_pos hr₀ hκ
    have heL : e ≤ L/64 := by
      refine (div_le_iff₀ hκ).mpr (hr.trans (le_of_eq ?_))
      ring
    have heκ : e*κ = r := div_mul_cancel₀ r hκ.ne'
    have hrL : r ≤ L/64 := by rw [← heκ]; exact (mul_le_of_le_one_right he.le hκ₁.le).trans heL
    let W : Table := MvPolynomial.X (l,base)
    have hfar : 2 < L/8/e := (lt_div_iff₀ he).mpr (by linarith only [heL,hL])
    have hin : slide i κ W - W ∈ Clean (ball 0 (L/8/e)) := by
      have h₃ (t : ℝ) (ht : t ∈ Set.Icc 0 (unit/256)) : slide i t W ∈ Clean (ball 0 (L/8/e)) := by
        have h₄ : slide i t W = MvPolynomial.X (l,base + t • axis i) := by
          change push _ _ _ = _
          rw [push_leg,one_smul]
        rw [h₄]
        exact clean_leg l (inner_unit_ball (by linarith only [hfar,hu₁,hu]) (base_free ht))
      have h₅ := h₃ 0 ⟨le_rfl,by positivity⟩
      rw [slide_zero (clean_leg l (Set.mem_singleton base))] at h₅
      exact Submodule.sub_mem _ (h₃ κ ⟨hκ.le,le_rfl⟩) h₅
    have hstep := (Priced.stretch hν hS hp hw hQ hU (by linarith only [hfar]) he hin
      (h₁ l i κ ⟨hκ.le,le_rfl⟩ _ hfar)).smul (e^Δ)⁻¹
    have hep : 0 < e^Δ := Real.rpow_pos_of_pos he _
    have hst (x : Point 2) : stretch Δ e (MvPolynomial.X (l,x)) = e^Δ • (MvPolynomial.X (l,e • x) : Table) :=
      push_leg _ _ l x
    have hsl : slide i κ W = MvPolynomial.X (l,base + κ • axis i) := by
      change push _ _ _ = _
      rw [push_leg,one_smul]
    have hstepT : (e^Δ)⁻¹ • stretch Δ e (slide i κ W - W) =
        MvPolynomial.X (l,e • base + r • axis i) - MvPolynomial.X (l,e • base) := by
      rw [map_sub,hsl,hst,hst,← smul_sub,inv_smul_smul₀ hep.ne',smul_add,smul_smul,heκ]
    have hL8 : 0 < L/8 := by positivity
    rw [hstepT,mul_div_cancel₀ _ he.ne',abs_of_pos (inv_pos.mpr hep)] at hstep
    have hvalue : (e^Δ)⁻¹ * (M/(L/8/e)^(Δ+1/2)) = M * κ⁻¹^(1/2:ℝ) / (L/8)^(Δ+1/2) * r^(1/2:ℝ) := by
      have h₃ : e^(1/2:ℝ) = r^(1/2:ℝ) * κ⁻¹^(1/2:ℝ) := by
        rw [← Real.mul_rpow hr₀.le (inv_pos.mpr hκ).le,← div_eq_mul_inv]
      rw [Real.div_rpow hL8.le he.le,Real.rpow_add he,h₃]
      field_simp
    rw [hvalue] at hstep
    have hin' : (MvPolynomial.X (l,e • base + r • axis i) - MvPolynomial.X (l,e • base) : Table) ∈
        Clean (ball 0 (L/8)) := by
      have h₃ : ‖e • base‖ ≤ L/64 := by
        rw [norm_smul,Real.norm_of_nonneg he.le]
        exact (mul_le_of_le_one_right he.le hbase).trans heL
      have h₄ : ‖r • (axis i : Point 2)‖ ≤ L/64 := by
        rw [norm_smul,haxis,mul_one,Real.norm_of_nonneg hr₀.le]
        exact hrL
      refine Submodule.sub_mem _ (clean_leg l ?_) (clean_leg l ?_)
      · rw [mem_ball_zero_iff]
        exact (norm_add_le _ _).trans_lt (by linarith only [h₃,h₄,hL])
      · rw [mem_ball_zero_iff]
        linarith only [h₃,hL]
    have h₃ := h₂ hQ (n := 1) (fun _ => v - e • base) (fun _ => L/8) (fun _ => M * κ⁻¹^(1/2:ℝ) / (L/8)^(Δ+1/2) * r^(1/2:ℝ))
      (fun _ => MvPolynomial.X (l,e • base + r • axis i) - MvPolynomial.X (l,e • base)) hL (fun _ => hL8) (fun _ => hin')
      (fun a b hab => absurd (Subsingleton.elim a b) hab) (fun _ => by
        have h₃ : ‖e • base‖ ≤ L/64 := by
          rw [norm_smul,Real.norm_of_nonneg he.le]
          exact (mul_le_of_le_one_right he.le hbase).trans heL
        have h₄ := norm_sub_le v (e • base)
        linarith only [h₃,h₄,hv,hL]) (fun _ => hstep)
    simp only [Finset.univ_unique,Finset.prod_singleton,pow_one,map_sub,place_leg,add_sub_cancel] at h₃
    rw [show e • base + r • axis i + (v - e • base) = v + r • axis i by abel] at h₃
    exact h₃.mono (le_of_eq (by unfold D; ring))
  refine ⟨D,κ*L/64,hD,by positivity,fun l i v r hv hr => ?_⟩
  rcases lt_trichotomy r 0 with h | h | h
  · rw [abs_of_neg h] at hr ⊢
    have hrL : -r ≤ L/64 := hr.trans (by
      have := mul_le_of_le_one_left hL.le hκ₁.le
      linarith only [this])
    have h₃ := (hpos l i (v + r • axis i) (-r) (by
      have h₄ := norm_add_le v (r • axis i)
      rw [norm_smul,haxis,mul_one,Real.norm_of_nonpos h.le] at h₄
      linarith only [h₄,hv,hrL,hL]) (neg_pos.mpr h) hr).smul (-1)
    have hback : v + r • (axis i : Point 2) + (-r) • axis i = v := by rw [neg_smul,add_neg_cancel_right]
    rw [hback,neg_one_smul,neg_sub,abs_neg,abs_one,one_mul] at h₃
    exact h₃
  · subst h
    rw [zero_smul,add_zero,sub_self,abs_zero,Real.zero_rpow (by norm_num),mul_zero]
    have h₃ := (hpos l i v (κ*L/64) (by linarith only [hv,hL]) (by positivity) le_rfl).smul 0
    rwa [zero_smul,abs_zero,zero_mul] at h₃
  · rw [abs_of_pos h] at hr ⊢
    exact hpos l i v r (by linarith only [hv,hL]) h hr

/-- The difference of two near fields is small in every box. -/
theorem spin_shift (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) (hΔ : 0 ≤ Δ) {L : ℝ}
    (hL : 0 < L) : ∃ M h₀ : ℝ, 0 ≤ M ∧ 0 < h₀ ∧ ∀ (l : Fin 2) (h : Point 2), ‖h‖ ≤ h₀ →
      Priced hν F p Q (MvPolynomial.X (l,h) - MvPolynomial.X (l,0)) L (M*‖h‖^(1/2:ℝ)) := by
  obtain ⟨M,h₀,hM,hh₀,h₁⟩ := spin_axis hν hS hp hw hQ hs s hΔ hL
  refine ⟨3*M,min h₀ (L/24),by positivity,lt_min hh₀ (by positivity),fun l h hh => ?_⟩
  have hc (i : Fin 3) : |h i| ≤ ‖h‖ := norm_le_pi_norm h i
  have hn (i : Fin 3) : ‖h i • (axis i : Point 2)‖ ≤ L/24 := by
    rw [norm_smul,axis,Pi.norm_single,norm_one,mul_one]
    exact (hc i).trans (hh.trans (min_le_right _ _))
  have hstep (i : Fin 3) (v : Point 2) (hv : ‖v‖ ≤ L/8) :=
    (h₁ l i v (h i) hv ((hc i).trans (hh.trans (min_le_left _ _)))).mono
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hc i) (by norm_num)) hM)
  have h₂ := hstep 0 0 (by rw [norm_zero]; positivity)
  have h₃ := hstep 1 (0 + h 0 • axis 0) (by rw [zero_add]; linarith only [hn 0,hL])
  have h₄ := hstep 2 (0 + h 0 • axis 0 + h 1 • axis 1) (by
    rw [zero_add]
    exact (norm_add_le _ _).trans (by linarith only [hn 0,hn 1,hL]))
  have h₅ := (h₂.add h₃).add h₄
  have h₆ : 0 + h 0 • axis 0 + h 1 • axis 1 + h 2 • axis 2 = h := by
    funext j
    fin_cases j <;> simp [axis]
  rw [h₆] at h₅
  have h₇ : (MvPolynomial.X (l,0 + h 0 • axis 0) - MvPolynomial.X (l,0) +
      (MvPolynomial.X (l,0 + h 0 • axis 0 + h 1 • axis 1) - MvPolynomial.X (l,0 + h 0 • axis 0)) +
      (MvPolynomial.X (l,h) - MvPolynomial.X (l,0 + h 0 • axis 0 + h 1 • axis 1)) : Table) =
      MvPolynomial.X (l,h) - MvPolynomial.X (l,0) := by abel
  rw [h₇] at h₅
  exact h₅.mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
