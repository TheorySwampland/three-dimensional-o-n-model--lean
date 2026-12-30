module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.First
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Plan
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Iterate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The high part of a free wall prediction loses a power above two.
At a fixed integer ratio this pays for the induction on the residual.
The bounded part uses the inversion-odd sixth-moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Gain

open NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Gap.Report (trim trim_le)
open Current.Lattice.Sector (test_enlarge test_trim cuts)
open Shell (mirror)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {a p ε C U M A : ℝ} {b k r s N : ℕ}

private theorem ratio (hp : p < a) (M : ℝ) :
    ∃ b : ℕ, 512 ≤ b ∧ M * ((1:ℝ)/b)^a ≤ (2*(b:ℝ)^p)⁻¹ := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨b,hb,he⟩ := ((eventually_ge_atTop 512).and (ht.eventually_ge_atTop (2*M))).exists
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  change 2*M ≤ (b:ℝ)^(a-p) at he
  rw [Real.rpow_sub hb',le_div_iff₀ (by positivity)] at he
  refine ⟨b,hb,?_⟩
  rw [Real.div_rpow zero_le_one hb'.le,Real.one_rpow,← mul_div_assoc,mul_one,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

private theorem norm_six (hX : IsBoundedObservable X)
    (hM : 0 ≤ M) (hx : ∀ σ, |X σ| ≤ M) :
    MemLp X 6 ν.toMeasure ∧ (eLpNorm X 6 ν.toMeasure).toReal ≤ M := by
  have hm := hX.1.aestronglyMeasurable (μ := ν.toMeasure)
  have he : ∀ᵐ σ ∂ν.toMeasure, ‖X σ‖ ≤ M := .of_forall fun σ => by
    rw [Real.norm_eq_abs]
    exact hx σ
  refine ⟨MemLp.of_bound hm M he, ?_⟩
  have hn := eLpNorm_le_of_ae_bound (p := 6) hm he
  rw [measure_univ,ENNReal.one_rpow,one_mul] at hn
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hM)

private theorem bounded (hp : p ≤ 2+ε) (hU : 0 < U) (h : OddGain ν ε U) :
    ∃ k : ℕ, 9 ≤ k ∧ ∀ᶠ r : ℕ in atTop, ∀ X : Observable, Odd.Test r X →
      ∀ W : ℝ, 0 ≤ W → (∀ σ, |X σ| ≤ W) → ∀ s : ℕ, k*r ≤ s →
        mirror ν X s ≤ U * ((r:ℝ)/s)^p * W := by
  obtain ⟨k,hk⟩ := h
  refine ⟨max k 9,le_max_right ..,?_⟩
  filter_upwards [hk,eventually_gt_atTop 0] with r hr hr' X hX W hW hsup s hs
  have hrs := (Nat.le_mul_of_pos_left r (by omega : 0 < max k 9)).trans hs
  have hs' := hr'.trans_le hrs
  have ht : (r:ℝ)/s ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hs')).mpr (by exact_mod_cast hrs)
  obtain ⟨hm,hn⟩ := norm_six (ν := freeCube (2*r)) hX.bounded hW hsup
  refine (hr X (hX.local ν) (fun O => hX.invariant O (Set.mem_univ _))
    (by simpa only [Odd.Parity.full_point] using hX.odd) hm s
    ((Nat.mul_le_mul_right r (le_max_left ..)).trans hs)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) ht hp) hU.le) hn
    ENNReal.toReal_nonneg (by positivity)

private theorem iterate (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hA : 0 < A) (hC : 0 < C) (hM : 0 < M) (hk : 9 ≤ k) (hb : 512 ≤ b)
    (hN : 0 < N) (hc : A * ((k:ℝ)*b)^p ≤ C) (hc' : 2*U*M*(b:ℝ)^p ≤ C)
    (hb' : M * ((1:ℝ)/b)^a ≤ (2*(b:ℝ)^p)⁻¹)
    (hbase : ∀ r : ℕ, 0 < r → ∀ X, Measurable X → MemLp X 2 ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8*r < s → mirror ν X s ≤ A * prediction X r)
    (hcut : ∀ r : ℕ, N ≤ r → ∀ X : Observable, Odd.Test r X →
      prediction (X - trim (Report.wall (b*r) X) (M * prediction X r)) (b*r) ≤
        M * ((r:ℝ)/((b*r:ℕ):ℝ))^a * prediction X r)
    (hbound : ∀ r : ℕ, N ≤ r → ∀ X : Observable, Odd.Test r X →
      ∀ W : ℝ, 0 ≤ W → (∀ σ, |X σ| ≤ W) → ∀ s : ℕ, k*r ≤ s →
        mirror ν X s ≤ U * ((r:ℝ)/s)^p * W) (s : ℕ) :
    ∀ r : ℕ, N ≤ r → k*r ≤ s → ∀ X : Observable, Odd.Test r X →
      mirror ν X s ≤ C * ((r:ℝ)/s)^p * prediction X r := by
  suffices ∀ d r : ℕ, s-r = d → N ≤ r → k*r ≤ s → ∀ X : Observable, Odd.Test r X →
      mirror ν X s ≤ C * ((r:ℝ)/s)^p * prediction X r from fun r => this (s-r) r rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hd hr hs X hX
    have hr' := hN.trans_le hr
    have h8 := (Nat.mul_lt_mul_of_pos_right (by omega : 8 < k) hr').trans_le hs
    have hx := hX.local ν
    have hm := prediction_nonneg X r
    by_cases h : s < k*(b*r)
    · exact (hbase r hr' X hx.measurable hx.memLp hx.dependsOn s h8).trans
        (mul_le_mul_of_nonneg_right (base_le hp hA hc (by omega) h) hm)
    have hkr := le_of_not_gt h
    have hbr : r < b*r := lt_mul_of_one_lt_left hr' (by omega)
    have hbs := (Nat.le_mul_of_pos_left (b*r) (by omega : 0 < k)).trans hkr
    let W := M * prediction X r
    let Y := trim (Report.wall (b*r) X) W
    have hw : 0 ≤ W := mul_nonneg hM.le hm
    have hY : Odd.Test (b*r) Y := test_trim (Report.wall_test hX (by omega) hbr.le) W
    have hZ := (test_enlarge hX hbr.le).sub hY
    have hz := ih (s-b*r) (by omega) (b*r) rfl (hr.trans hbr.le) hkr _ hZ
    have hy := hbound _ (hr.trans hbr.le) Y hY W hw (trim_le _ hw) s hkr
    have hres := hcut r hr X hX
    have he : (r:ℝ)/((b*r:ℕ):ℝ) = 1/b := by
      rw [Nat.cast_mul]
      field_simp
    rw [he] at hres
    have hres' := hres.trans (mul_le_mul_of_nonneg_right hb' hm)
    have h₁ := hY.local ν
    have h₂ := hZ.local ν
    have hadd := Shell.mirror_add_le hν h₁.measurable h₁.memLp h₁.dependsOn
      h₂.measurable h₂.memLp h₂.dependsOn hbs
    rw [show Y + (X - Y) = X by abel] at hadd
    exact hadd.trans ((add_le_add hy (hz.trans (mul_le_mul_of_nonneg_left hres'
      (by positivity)))).trans (step_le (by omega) hc' hm))

/-- The same strict mirror power holds for every odd invariant reading
normalized only by the first absolute prediction at its source wall. -/
theorem strict (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ p > (2:ℝ), ∃ C > (0:ℝ), ∃ k : ℕ, 9 ≤ k ∧ ∀ᶠ r : ℕ in atTop,
      ∀ X : Observable, Odd.Test r X → ∀ s : ℕ, k*r ≤ s →
        mirror ν X s ≤ C * ((r:ℝ)/s)^p * prediction X r := by
  obtain ⟨a,M,ha,hM,hcut⟩ := cuts ht
  obtain ⟨ε,U,hε,_,hU,hodd⟩ := oddGain_of_singleBox hν ht
    ((Equator.Window.Ramp.Shell.nine_free hν).single_of_twist ht)
  obtain ⟨p,hp,ha'⟩ := exists_between (lt_min ha (by linarith : 2 < 2+ε))
  obtain ⟨k,hk,hbound⟩ := bounded (le_min_iff.mp ha'.le).2 hU hodd
  obtain ⟨b,hb,hr⟩ := ratio (lt_min_iff.mp ha').1 M
  obtain ⟨A,hA,hbase⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hcut.and (hbound.and (eventually_gt_atTop 0)))
  let C := max (A * ((k:ℝ)*b)^p) (2*U*M*(b:ℝ)^p)
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨p,hp,C,hC,k,hk,?_⟩
  have hstep := iterate hν (by linarith : 0 < p) hA hC hM hk hb (hN N le_rfl).2.2
    (le_max_left ..) (le_max_right ..) hr hbase
    (fun r hr X hX => (hN r hr).1 _ (Nat.mul_le_mul_right r hb) X hX.bounded hX.support)
    (fun r hr => (hN r hr).2.1)
  filter_upwards [eventually_ge_atTop N] with r hr X hX s hs
  exact hstep s r hr hs X hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Gain
end
