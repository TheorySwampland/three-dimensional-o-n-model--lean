module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Support

/-! The relative moments pay for products of clocks at all local
windows. At scale v a single positive tolerance works for all products
with at most v factors, independently of the test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone.State (Window place)
open Long.Cone.Order (Windows Medium load final tally final_order final_one final_mono final_scale)
open Height.Wave (Space)
open Relative (duration duration_pos)
open Relative.Probe (frame)
open NearLeg (width)
open Threshold
open Arrival
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ}
  {φ : Space → ℝ} {R p C : ℝ} {l : List (Space → ℝ)}

abbrev Interior (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival)
    (v : ℕ) (δ : ℝ) : Prop :=
  Weak.Interior ν (Relative.Weak.State.ofGraph S.graph S.q S.P) (frame S.o v) δ

theorem exists_allowance (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (hp' : p < 3) (v : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ boxSum ν (2^v)/(↑(2^v:ℕ):ℝ)^3 ∧
      ∀ k ≤ v, δ ≤ ((Margin.powers hν hp hp' 5 k).choose_spec.2 v).choose := by
  obtain ⟨d,hd,hk⟩ := Weak.uniform v
    (fun k δ => δ ≤ ((Margin.powers hν hp hp' 5 k).choose_spec.2 v).choose) fun k =>
      ⟨_,((Margin.powers hν hp hp' 5 k).choose_spec.2 v).choose_spec.1,fun _ h => h⟩
  have hm := div_pos (boxSum_pos hν (2^v)) (show (0:ℝ) < (↑(2^v:ℕ):ℝ)^3 by positivity)
  exact ⟨min d _,lt_min hd hm,min_le_right _ _,hk (lt_min hd hm) (min_le_left _ _)⟩

def allowance (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (hp' : p < 3) (v : ℕ) := (exists_allowance hν hp hp' v).choose

theorem allowance_pos (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (hp' : p < 3) (v : ℕ) : 0 < allowance hν hp hp' v :=
  (exists_allowance hν hp hp' v).choose_spec.1

/-- The products of clocks from an arbitrary vertex to the panel are paid by its row. -/
theorem load_row (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (hR : R < 16) (hC : 0 ≤ C) (hl : Windows l R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
      Interior ν S v (allowance hν hp hp' v) → l.length ≤ v → width ν p v ≤ C * Qualification.amplitude ν (2^v) →
        ∀ σ : S.I → ℝ≥0∞, load S.graph σ
          (l.map (medium hν v S h.nonneg).mark : List (S.I → ℝ≥0∞))
          (onPanel S v) S.q ≤ ∑ a, σ a *
            ENNReal.ofReal (K * ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨K,hK,hk⟩ := clocks_panel (p := p) hν hM hR hC hl
  let A := (Margin.powers hν hp hp' 5 l.length).choose
  have hA : 0 < A := (Margin.powers hν hp hp' 5 l.length).choose_spec.1
  refine ⟨K*A,by positivity,fun S v h hpr hlv hw σ => ?_⟩
  set N := medium hν v S h.nonneg
  have hq := h.nonneg
  let Y : Reading S.I := fun r =>
    ENNReal.ofReal (Marked.unitTime (S.panel v) (duration ν p v) r ^ l.length)
  have hY : Measurable Y := ((Marked.measurable_unitTime _ _).pow_const _).ennreal_ofReal
  have h₁ : load S.graph σ (l.map N.mark : List (S.I → ℝ≥0∞)) (onPanel S v) S.q ≤
      final S.graph σ [] (onPanel S v) (fun r => ENNReal.ofReal K * Y r) S.q := by
    have h₀ := final_order S.graph (σ := σ) (τ := onPanel S v) (q := S.q) hq
      (l.map N.mark : List (S.I → ℝ≥0∞)) (X := fun _ => 1) measurable_const
    rw [final_one S.graph hq] at h₀
    refine h₀.trans (final_mono S.graph hq fun r _ hr => ?_)
    have ht : tally (l.map N.mark : List (S.I → ℝ≥0∞)) S.q r = ENNReal.ofReal (N.clocks l r) :=
      N.tally_clocks (fun φ hφ => (hl φ hφ).nonneg) hr
    rw [mul_one,ht,← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hk S v h hw r hr)
  refine h₁.trans ?_
  have hδ := allowance_pos hν hp hp' v
  have hkδ := (exists_allowance hν hp hp' v).choose_spec.2.2 l.length hlv
  rw [final_scale S.graph hY,panel_law _ hY,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h₂ := ((Margin.powers hν hp hp' 5 l.length).choose_spec.2 v).choose_spec.2
    S.graph (q := S.q) (D := S.panel v) (T := S.panel v)
    (Y := S.panel v) S.loc S.P (o := Relative.Probe.base S.o v) hq h.upper
    (fun x hx => h.right x (panel_subset hM hx)) (fun x hx => h.clock x (panel_subset hM hx))
    (hpr.mono hδ hkδ) (h.panel_eq hM) (Finset.Subset.refl _) (Finset.Subset.refl _) a
  rw [mul_left_comm,mul_assoc K,ENNReal.ofReal_mul hK]
  exact mul_le_mul_right (mul_le_mul_right h₂ _) _

/-- All loads from the active vertex to the panel are bounded. -/
theorem source_bounded (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (hR : R < 16) (hC : 0 ≤ C) (hl : Windows l R) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
      Interior ν S v (allowance hν hp hp' v) → l.length ≤ v → width ν p v ≤ C * Qualification.amplitude ν (2^v) →
        load S.graph (fun x => ENNReal.ofReal (active v S x))
          (l.map (medium hν v S h.nonneg).mark : List (S.I → ℝ≥0∞))
          (onPanel S v) S.q ≤ K := by
  obtain ⟨K,hK,hk⟩ := load_row hν hp hp' hM hR hC hl
  refine ⟨ENNReal.ofReal K,ENNReal.ofReal_ne_top,fun S v h hpr hlv hw => (hk S v h hpr hlv hw _).trans ?_⟩
  have hrow := h.row_pos
  rw [Finset.sum_eq_single_of_mem S.a (Finset.mem_univ _) fun x _ hx => by
    rw [Arrival.active,ite_eq_right hx,ENNReal.ofReal_zero,zero_mul],Arrival.active,ite_eq_left rfl,
    ← ENNReal.ofReal_mul (inv_pos.mpr hrow).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  change (S.row v)⁻¹ * (K * S.row v) = K
  field_simp

/-- All loads from a local window to the panel are bounded in the units of the local legs. -/
theorem spot_bounded (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (hR : R < 16) (hC : 0 ≤ C) (hl : Windows l R) (hκ : Window φ R) (D : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
      Interior ν S v (allowance hν hp hp' v) → l.length ≤ v → width ν p v ≤ C * Qualification.amplitude ν (2^v) →
        boxSum ν (2^v) ≤ D * (((2:ℝ)^v)^3 * axial ν (2^v)) →
          load S.graph (medium hν v S h.nonneg |>.spot φ)
            (l.map (medium hν v S h.nonneg).mark : List (S.I → ℝ≥0∞))
            (onPanel S v) S.q ≤ K := by
  obtain ⟨K,hK,hk⟩ := load_row hν hp hp' hM hR hC hl
  obtain ⟨B,hB,hb⟩ := Long.Cone.Order.Window.bounded hκ
  refine ⟨ENNReal.ofReal (B*K*(Margin.ceiling*D)),ENNReal.ofReal_ne_top,fun S v h hpr hlv hw hs =>
    (hk S v h hpr hlv hw _).trans ?_⟩
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hU : 0 < axial ν (2^v) := Harmonic.Pair.positive hν .magnetic _
  have hU₂ : 0 < (((2:ℝ)^v)^3)^2 * axial ν (2^v) := mul_pos (pow_pos hV 2) hU
  have hrow (a : S.I) : 0 ≤ ∑ b ∈ S.panel v, response S.graph S.q a b :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  have hr (x : Site) (hx : x ∈ frame S.o v) := h.right x (panel_subset hM hx)
  have hi : Set.InjOn S.P (frame S.o v) := fun x hx y hy he =>
    (hr _ hx).symm.trans ((congrArg S.loc he).trans (hr _ hy))
  have hmag : mag S.graph S.q (S.panel v) ≤ Margin.ceiling * Long.Margin.bulk ν v :=
    Margin.mag_upper hν hi (fun x hx => h.clock x (panel_subset hM hx)) hpr.toStrong
      (exists_allowance hν hp hp' v).choose_spec.2.1 (h.panel_eq hM)
  have hsum : ∑ a : S.I, φ (place v S.o (S.loc a)) / ((((2:ℝ)^v)^3)^2 * axial ν (2^v)) *
      (K * ∑ b ∈ S.panel v, response S.graph S.q a b) ≤
        B*K/((((2:ℝ)^v)^3)^2 * axial ν (2^v)) * mag S.graph S.q (S.panel v) := by
    rw [mag,Finset.mul_sum,← Finset.sum_subset (Finset.subset_univ (S.panel v)) fun a _ ha => by
      rw [hκ.outside _ (not_le.mp fun h => ha (place_panel hR h)),zero_div,zero_mul]]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hU₂.le
    have := mul_le_mul_of_nonneg_right (hb (place v S.o (S.loc a))) (mul_nonneg hK (hrow a))
    change _ ≤ B*K*∑ b ∈ S.panel v, response S.graph S.q a b
    linarith only [this]
  have hterm (a : S.I) : (medium hν v S h.nonneg).spot φ a *
      ENNReal.ofReal (K * ∑ b ∈ S.panel v, response S.graph S.q a b) = ENNReal.ofReal
        (φ (place v S.o (S.loc a)) / ((((2:ℝ)^v)^3)^2 * axial ν (2^v)) *
          (K * ∑ b ∈ S.panel v, response S.graph S.q a b)) := by
    rw [ENNReal.ofReal_mul (div_nonneg (hκ.nonneg _) hU₂.le)]
    rfl
  simp only [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (div_nonneg (hκ.nonneg _) hU₂.le)
    (mul_nonneg hK (hrow a))]
  refine ENNReal.ofReal_le_ofReal (hsum.trans ?_)
  have hc : 0 ≤ Margin.ceiling := Margin.ceiling_pos.le
  calc _ ≤ B*K/((((2:ℝ)^v)^3)^2 * axial ν (2^v)) * (Margin.ceiling *
        (((2:ℝ)^v)^3 * (D * (((2:ℝ)^v)^3 * axial ν (2^v))))) := by
        refine mul_le_mul_of_nonneg_left (hmag.trans (mul_le_mul_of_nonneg_left ?_ hc))
          (by positivity)
        rw [Long.Margin.bulk]
        push_cast
        exact mul_le_mul_of_nonneg_left hs hV.le
    _ = _ := by field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
