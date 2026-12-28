module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Return

/-! The marked time of the closing path is an insertion with three
negative labels at the terminal vertex. Subtract that insertion to
obtain a line to the mark followed by one physical field leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange

open MeasureTheory NonGaussian Bridge
open Scaling.Thermal.Length
open scoped ENNReal
open StatisticalMechanics.Susceptibility.Average
open Sector
open Trail (Weight Radius token line route)
open Time.Weak (point)


variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]

theorem loop_eq (W : Bridge.Graph I E) {Q : I → ℝ} (hq : 0 ≤ Q) (x b i : I) :
    2 * Q b * (loop W Q x b i).toReal =
      residual W Q (Pi.single i 1 + Pi.single i 1 + Pi.single x 1)
        (Pi.single b 1 + Pi.single b 1 + Pi.single b 1) := by
  let p : I → ℕ := Pi.single i 1 + Pi.single i 1
  let n : I → ℕ := Pi.single b 1 + Pi.single b 1
  let A : I → Prop := (· = b)
  have hn : ∀ y : I, (n + Pi.single b 1 : I → ℕ) y ≠ 0 → A y := by
    intro y hy
    by_contra he
    have hne : y ≠ b := he
    exact hy (by simp [n,hne])
  have h := Arrival.rejoin W (a := x) (A := A) hq p (n + Pi.single b 1) hn
  let R := fun (_ : I) (r : I → ℝ) => ENNReal.ofReal (pairResponse W r b b i / 2)
  have hm (j : I) : Measurable (R j) :=
    ((continuous_pairResponse W b b i).div_const 2).measurable.ennreal_ofReal
  have hc := mul_nonneg zero_le_two (hq b)
  have he (j : I) (hj : A j) (r : I → ℝ) (hr : 0 ≤ r) (hb : r b = Q b) :
      ENNReal.ofReal (2 * Q b) * R j r = ENNReal.ofReal
        (residual W r (p + Pi.single j 1) (n + Pi.single b 1)) := by
    change j = b at hj
    subst j
    have he₁ : residual W r p n = pairResponse W r b b i :=
      (residual_comm W r p n).trans (residual_pair W hr b b i)
    have he₂ : residual W r (p + Pi.single b 1) (n + Pi.single b 1) =
        residual W r p n * Q b := by
      rw [Sector.residual,Sector.residual,Degree.cancel W hr,hb]
      ring
    unfold R
    rw [← ENNReal.ofReal_mul hc,he₂,he₁]
    congr 1
    ring
  have he' : ENNReal.ofReal (2 * Q b) * loop W Q x b i =
      ENNReal.ofReal (residual W Q (p + Pi.single x 1) (n + Pi.single b 1)) := by
    unfold loop
    rw [← Arrival.enter_mul W _ hm,← h]
    exact le_antisymm
      (Arrival.enter_mono W hq fun j hj r hr _ hh => (he j hj r hr (hh b rfl)).le)
      (Arrival.enter_mono W hq fun j hj r hr _ hh => (he j hj r hr (hh b rfl)).ge)
  have ht := congrArg ENNReal.toReal he'
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal (residual_nonneg ..)] at ht
  exact ht

variable (G : Bridge.Graph I E) {f : I → ℝ} (hf : 0 ≤ f) {u : ℝ}

omit [DecidableEq I] [Fintype I] in
private theorem table_le {q : I → ℝ} (hq : q ≤ 1) (hu : u ≤ 1) : Source.table q u ≤ 1 := by
  rintro (_|x)
  · exact hu
  exact hq x

theorem mark_field (hu : 0 ≤ u) (x i : I) :
    tag G hf u (token none + token (some x)) (token (some i) + token (some i)) =
      (2:ℝ) • line G x i (u • endAt G f i (partition G hf u)) +
      endAt G f x (tag G hf u (token (some i) + token (some i)) (token none + token none)) := by
  rw [extract_two G hf hu,tag_comm G hf (token none),one_field G hf hu,
    tag_comm G hf (token none + token none)]

theorem return_eq (hu : 0 < u) (q : Radius I) (x i : I) :
    endAt G f x (tag G hf u (token (some i) + token (some i)) (token none + token none)) q =
      partition G hf u q * (2 * (loop (attach G hf) (Source.table q.val u) (some x) none
        (some i)).toReal) := by
  have he := extract_field G hf hu.le (token (some i) + token (some i))
    (token none + token none) (by intro y; simp [token]) x
  apply mul_left_cancel₀ hu.ne'
  rw [← smul_eq_mul,← ContinuousMap.smul_apply,← he,tag_eq]
  unfold token
  rw [← loop_eq _ (Source.table_nonneg q.property.1 hu.le)]
  change _ * (2 * u * _) = u * _
  ring

theorem point_eq (hu : 0 < u) (hu' : u ≤ 1) (q : Radius I) (x i : I) :
    point (attach G hf) (Source.table q.val u) (some x) none (some i) =
      line G x i (route G (fun y => f y/2) i (partition G hf u)) q * u / partition G hf u q := by
  have hq := Source.table_nonneg q.property.1 hu.le
  have hQ := table_le q.property.2 hu'
  have h₁ := congrArg (fun F : Weight I => F q) (mark_field G hf hu.le x i)
  rw [tag_eq,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,map_smul,
    ContinuousMap.smul_apply,smul_eq_mul,return_eq G hf hu] at h₁
  simp only [token,residual_pair _ hq] at h₁
  have h₂ := real_decompose (attach G hf) hq hQ (some x) none (some i)
  apply (eq_div_iff (partition_pos G hf u q).ne').mpr
  unfold endAt at h₁
  linarith only [h₁,congrArg (fun r => partition G hf u q * r) h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange
end
