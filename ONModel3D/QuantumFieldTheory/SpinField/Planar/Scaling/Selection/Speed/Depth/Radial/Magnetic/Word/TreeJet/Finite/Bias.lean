module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Finite.Exterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A wall bound on all annulus residuals controls the entire prediction and any choice of signs for the reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real
open Critical MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed Stress.Fixed.Construction
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {I : Type} [Fintype I] {m n : ℕ} {X Y : Observable} {K C δ : ℝ}

def bias (p : I → Observable) (f : I → ℝ) (X : Observable) (i : I) : Observable :=
  fun σ => p i σ * (X σ-f i)

def resolved (p : I → Observable) (f : I → ℝ) : Observable :=
  fun σ => ∑ i, p i σ * f i

def paid (n : ℕ) (p : I → Observable) (f : I → ℝ) :=
  ∫ σ, resolved p (fun i => |f i|) σ ∂(freeCube n).toMeasure

structure Random (p : I → Observable) : Prop where
  bounded : ∀ i, IsBoundedObservable (p i)
  nonneg : ∀ i σ, 0 ≤ p i σ
  total : ∀ σ, ∑ i, p i σ = 1

namespace Random

variable {p : I → Observable} (h : Random p)
include h

theorem resolved_bounded (f : I → ℝ) : IsBoundedObservable (resolved p f) := by
  have hv (i) : IsBoundedObservable (fun σ => p i σ * f i) :=
    (h.bounded i).mul (IsBoundedObservable.of_continuous continuous_const)
  have he : resolved p f = ∑ i, fun σ => p i σ * f i :=
    by funext σ; rw [Finset.sum_apply]; rfl
  rw [he]
  exact IsBoundedObservable.finsetSum _ hv _

theorem bias_bounded (hx : IsBoundedObservable X) (f : I → ℝ) (i : I) :
    IsBoundedObservable (bias p f X i) :=
  (h.bounded _).mul (hx.sub (IsBoundedObservable.of_continuous continuous_const))

theorem split (f : I → ℝ) (X : Observable) :
    X-resolved p f = ∑ i, bias p f X i := by
  funext σ
  simp only [Pi.sub_apply,Finset.sum_apply,resolved,bias,mul_sub,sum_sub_distrib,
    ← sum_mul,h.total,one_mul]

theorem bound {f : I → ℝ} (hf : ∀ i, |f i| ≤ K) (σ : Ω) :
    |resolved p f σ| ≤ K := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i _ => ?_)
    (show ∑ i, p i σ*K ≤ K from by rw [← sum_mul,h.total,one_mul]))
  rw [abs_mul,abs_of_nonneg (h.nonneg ..)]
  exact mul_le_mul_of_nonneg_left (hf _) (h.nonneg ..)

end Random

namespace Random

variable {p : I → Observable} (h : Random p)
include h

theorem resample (hn : 0 < n) (hm : m ≤ n) (hx : IsBoundedObservable X) (f : I → ℝ) :
    prediction (X-resolved p f) n ≤ ∑ i, wallReading (freeCube n) (bias p f X i) m := by
  rw [h.split]
  exact wall_sum hn hm _ (h.bias_bounded hx f)

theorem signed (hn : 0 < n) (hm : m ≤ n) (hx : IsBoundedObservable X)
    (f a : I → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    |(∫ σ, X σ * resolved p a σ ∂(freeCube n).toMeasure) -
      ∫ σ, resolved p (fun i => a i * f i) σ ∂(freeCube n).toMeasure| ≤
        ∑ i, wallReading (freeCube n) (bias p f X i) m := by
  rw [← integral_sub ((hx.mul (h.resolved_bounded a)).integrable _)
    ((h.resolved_bounded _).integrable _)]
  have he (σ : Ω) : X σ * resolved p a σ - resolved p (fun i => a i * f i) σ =
      ∑ i, a i * bias p f X i σ := by
    rw [resolved,resolved,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [bias]; ring
  simp_rw [he]
  exact free_error hn hm _ (h.bias_bounded hx f) _ ha

theorem positive (hn : 0 < n) (hm : m ≤ n) (hx : IsBoundedObservable X) (f : I → ℝ) :
    (∫ σ, resolved p f σ ∂(freeCube n).toMeasure) ≤
      (∫ σ, X σ ∂(freeCube n).toMeasure) +
        ∑ i, wallReading (freeCube n) (bias p f X i) m := by
  have he := h.signed hn hm hx f (fun _ => 1) (fun _ => abs_one.le)
  have ha (σ : Ω) : resolved p (fun _ => 1) σ = 1 := by
    simp only [resolved,mul_one,h.total]
  simp only [ha,mul_one,one_mul] at he
  linarith only [(abs_le.mp he).1]

end Random

namespace Random

variable {p : I → Observable} (h : Random p)
include h

theorem payment (hn : 0 < n) (hm : m ≤ n) (hx : IsBoundedObservable X)
    (hs : ∀ i, DependsOn (p i) (box (m-1) : Set Site)ᶜ) (f : I → ℝ) :
    paid n p f ≤ wallReading (freeCube n) X m +
      ∑ i, wallReading (freeCube n) (bias p f X i) n := by
  let a (i : I) : ℝ := if 0 ≤ f i then 1 else -1
  have ha (i : I) : |a i| ≤ 1 := by unfold a; split <;> norm_num
  have he (i : I) : a i*f i = |f i| := by
    unfold a
    split
    · rw [one_mul,abs_of_nonneg (by assumption)]
    rw [neg_one_mul,abs_of_neg (lt_of_not_ge (by assumption))]
  have hd : DependsOn (resolved p a) (box (m-1) : Set Site)ᶜ :=
    fun _ _ ht => sum_congr rfl fun i _ => congrArg (· * a i) (hs i ht)
  have h₁ := box_external hn hm hx (h.resolved_bounded a) hd (h.bound ha)
  have h₂ := h.signed hn (le_refl _) hx f a ha
  simp only [he] at h₂
  unfold paid
  linarith only [(abs_le.mp h₂).1,(abs_le.mp h₁).2]

end Random

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
