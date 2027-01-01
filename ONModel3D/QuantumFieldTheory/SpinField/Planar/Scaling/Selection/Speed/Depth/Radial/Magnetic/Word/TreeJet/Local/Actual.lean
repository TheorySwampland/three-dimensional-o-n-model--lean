module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adjust the constant term of a projected thin measurement to its direct physical prediction at the thicker ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}
variable (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

namespace Model

def average (f : I → ℝ) (o : Y) :=
  ∑ i, Q.conditional T P o i * f i

def correct (k : ℕ) (r δ : ℝ) (f : I → Direction) (g : Y → ℝ) (o : Y) :=
  Q.predict T P k r δ f o - C (Q.average T P (coeff 0 ∘ f) o) + C (g o)

theorem cost_correct (k : ℕ) (r δ : ℝ) (f : I → Direction) (g : Y → ℝ) :
    Q.fare T k r (Q.predict T P k r δ f - Q.correct T P k r δ f g) =
      ∑ o, Q.charge T o * |Q.average T P (coeff 0 ∘ f) o - g o| := by
  unfold fare
  refine sum_congr rfl fun o _ => ?_
  rw [Pi.sub_apply,correct,← sub_sub,sub_sub_cancel,← map_sub,testNorm,radius_C,realNorm_eq]

theorem average_bound (o : Y) (ho : 0 < Q.charge T o) {f : I → ℝ} (hf : ∀ i, f i ≤ K) :
    Q.average T P f o ≤ K := by
  refine (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hf i) (Q.conditional_nonneg T P o i)).trans ?_
  rw [← sum_mul,Q.conditional_total T P o ho,one_mul]

theorem cover (o : Y) (ho : 0 < Q.charge T o) (f : I → Direction)
    (hf : ∀ i, testNorm k r (f i - C (coeff 0 (f i))) ≤ δ) :
    testNorm k r (Q.plain T P f o - C (Q.average T P (coeff 0 ∘ f) o)) ≤ δ := by
  rw [plain,average,map_sum,← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun i _ => ?_)
    (Q.average_bound T P o ho hf))
  rw [map_mul,Function.comp_apply,← mul_sub]
  exact (scaled ..).trans_eq (by rw [abs_of_nonneg (Q.conditional_nonneg ..)])

end Model

namespace Model

theorem correction (o : Y) (ho : 0 < Q.charge T o) (hδ : 0 ≤ δ) (hd : δ ≤ 1/2)
    (f : I → Direction) (g : Y → ℝ)
    (hf : ∀ i, testNorm k r (f i - C (coeff 0 (f i))) ≤ δ)
    (hk : ∀ i, testNorm k r (f i) ≤ K) :
    testNorm k r (Q.correct T P k r δ f g o - C (g o)) ≤ δ*(4*K+1) := by
  rw [correct,add_sub_cancel_right,← sub_add_sub_cancel _ (Q.plain T P f o)]
  have hp := (Q.predict_change T P hδ hd k r f o).trans (mul_le_mul_of_nonneg_left
    (Q.average_bound T P o ho hk) (by positivity))
  exact (map_add_le_add _ _ _).trans
    ((add_le_add hp (Q.cover T P o ho f hf)).trans_eq (by ring))

theorem change_average (h : ∀ o, 0 < Q.charge T o) (f g : I → ℝ) :
    ∑ o, Q.charge T o * |Q.average T P f o-Q.average T P g o| ≤
      ∑ i, Q.charge P i * |f i-g i| := by
  conv_rhs =>
    enter [2,i,1]
    rw [← Q.right T P i]
  simp only [sum_mul]
  rw [sum_comm (f := fun i o => Q.charge (T.join P) (o,i) * |f i-g i|)]
  refine sum_le_sum fun o _ => ?_
  rw [average,average,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (h o).le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (Q.conditional_nonneg ..),← mul_assoc,conditional,
    mul_div_cancel₀ _ (h o).ne']

end Model

namespace Model
variable {η : ℝ}

theorem correction_cost (h : ∀ o, 0 < Q.charge T o)
    (f : I → Direction) (g : Y → ℝ) (v : I → ℝ)
    (h₁ : ∑ i, Q.charge P i * |coeff 0 (f i) - v i| ≤ η)
    (h₂ : ∑ o, Q.charge T o * |Q.average T P v o - g o| ≤ η) :
    Q.fare T k r (Q.predict T P k r δ f - Q.correct T P k r δ f g) ≤ 2*η := by
  rw [Q.cost_correct,two_mul]
  refine le_trans ?_ (add_le_add ((Q.change_average T P h (coeff 0 ∘ f) v).trans h₁) h₂)
  rw [← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (h o).le

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

/-! The corrected formal sensor has bounded magnitude and an arbitrarily small deviation from its physical initial value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] {I : ι → Type}
    [∀ i, Fintype (I i)] {k n : ℕ} {r δ η M K ε : ℝ}


variable {A : Type} [Fintype A] {S : Finset Site} {J : ι → Type} [∀ i, Fintype (J i)]
    {Q : Model (↥S → A)} {T : ∀ i, Kernel (↥S → A) (I i)}
    {R : ∀ i, Kernel (↥S → A) (J i)} {U : ι → Set Site}

structure SensorData (Q : Model (↥S → A)) (T : ∀ i, Kernel (↥S → A) (I i))
    (R : ∀ i, Kernel (↥S → A) (J i)) (k : ℕ) (r δ K η : ℝ)
    (f : ∀ i, J i → Direction) (v : ∀ i, J i → ℝ) (g : ∀ i, I i → ℝ) : Prop where
  cap : 1 ≤ K
  clipped : ∀ i y, |coeff 0 (f i y)| ≤ K
  variation : ∀ i y, testNorm k r (f i y-C (coeff 0 (f i y))) ≤ δ
  real : ∀ i y, |g i y| ≤ K
  thin : ∀ i, ∑ y, Q.charge (R i) y * |coeff 0 (f i y) - v i y| ≤ η
  thick : ∀ i, ∑ o, Q.charge (T i) o * |Q.average (T i) (R i) (v i) o - g i o| ≤ η

namespace SensorData

variable {f : ∀ i, J i → Direction} {v : ∀ i, J i → ℝ} {g : ∀ i, I i → ℝ}
    (h : SensorData Q T R k r δ K η f v g)

include h

omit [Fintype ι] [DecidableEq ι] in
theorem bound (hd : δ ≤ 1/2) (i : ι) (y : J i) : testNorm k r (f i y) ≤ 2*K := by
  have he := map_add_le_add (testNorm k r) (f i y-C (coeff 0 (f i y))) (C (coeff 0 (f i y)))
  rw [sub_add_cancel] at he
  refine he.trans ((add_le_add (h.variation i y) ?_).trans (by
    linarith only [hd,h.cap] : δ+K ≤ 2*K))
  simpa only [testNorm,radius_C,realNorm_eq] using h.clipped i y

omit [Fintype ι] [DecidableEq ι] in
theorem small (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (i : ι) (y : I i)
    (hy : 0 < Q.charge (T i) y) :
    testNorm k r (Q.correct (T i) (R i) k r δ (f i) (g i) y - C (g i y)) ≤ δ*(8*K+1) :=
  (Q.correction (T i) (R i) y hy hδ hd _ _ (h.variation i) (h.bound hd i)).trans_eq
    (by ring)

end SensorData

namespace SensorData

variable {f : ∀ i, J i → Direction} {v : ∀ i, J i → ℝ} {g : ∀ i, I i → ℝ}
    (h : SensorData Q T R k r δ K η f v g)

include h

omit [Fintype ι] [DecidableEq ι] in
theorem sensor_bound (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (i : ι) (y : I i)
    (hy : 0 < Q.charge (T i) y) :
    testNorm k r (Q.correct (T i) (R i) k r δ (f i) (g i) y) ≤ 6*K := by
  have he := map_add_le_add (testNorm k r)
    (Q.correct (T i) (R i) k r δ (f i) (g i) y - C (g i y)) (C (g i y))
  rw [sub_add_cancel] at he
  have hh : testNorm k r (C (g i y)) ≤ K := by
    simpa only [testNorm,radius_C,realNorm_eq] using h.real i y
  refine he.trans ((add_le_add (h.small hδ hd i y hy) hh).trans ?_)
  linarith only [h.cap,hd,mul_le_mul_of_nonneg_right hd (zero_le_one.trans h.cap)]

theorem calibrate (hs : ∀ i, Passage Q k r δ η (U i) (T i) (R i))
    (ha : Q.Faithful (Kernel.independent T) k r δ η) (he : 0 ≤ η)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hj : Pairwise fun i j => Disjoint (U i) (U j)) :
    testNorm k r (Q.law (∏ i, report (R i) (f i)) -
      Q.law (∏ i, report (T i) (Q.correct (T i) (R i) k r δ (f i) (g i)))) ≤
      2*η*(3*(6*K))^(Fintype.card ι+1) := by
  have hh : η ≤ 2*η := by linarith only [he]
  have hp (i : ι) : Passage Q k r δ (2*η) (U i) (T i) (R i) := by
    refine ⟨(hs i).annulus,(hs i).input,(hs i).positive,fun V hv => ?_⟩
    obtain ⟨a,hv⟩ := (hs i).replacement V hv
    exact ⟨a,le_trans hv hh⟩
  have hb : Q.Faithful (Kernel.independent T) k r δ (2*η) :=
    fun f K hK hf => (ha f K hK hf).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hK))
  exact reprice hp hb hd hu (by positivity) (by linarith only [h.cap]) f _
    (fun i y => (h.bound hu i y).trans (by linarith only))
    (fun i y => h.sensor_bound hd hu i y ((hs i).positive y)) hj
    (fun i => Q.correction_cost _ _ (hs i).positive (f i) (g i) (v i) (h.thin i) (h.thick i))

end SensorData

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
