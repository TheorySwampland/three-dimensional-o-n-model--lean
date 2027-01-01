module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Open
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! For a single term of the Gram subtraction, pass the exterior response across the wall before bounding either template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {P Q : Set Site} {X Y U V Z : Observable}
    {K M L N : ℝ}

variable {I : Type} {f g v : I → Observable}

def rank (ν : ProbabilityMeasure Ω) (X U : Observable) (c : ℝ)
    (Y : Observable) : Observable :=
  (c * ∫ σ, U σ * Y σ ∂ν.toMeasure) • X

theorem pair_bound (ν : ProbabilityMeasure Ω)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hx : ∀ σ, |X σ| ≤ K) (hy : ∀ σ, |Y σ| ≤ M) :
    |∫ σ, X σ * Y σ ∂ν.toMeasure| ≤ K*M := by
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono ((hX.mul hY).integrable ν).abs (integrable_const (K*M)) (fun σ => by
      rw [abs_mul]
      exact mul_le_mul (hx σ) (hy σ) (abs_nonneg _) ((abs_nonneg _).trans (hx σ)))

variable {c : ℝ}

theorem Plain.rank_term [Nonempty I] (h : Plain ν P f K) (hX : Exchange ν P X Y)
    (hU : Exchange ν Pᶜ U V) (hx : ∀ σ, |Y σ| ≤ L) (hu : ∀ σ, |V σ| ≤ L)
    (hc : |c| ≤ 2) :
    Plain ν P (fun i => rank ν X U c (f i)) (2*L^2*K) := by
  have hk := h.bound
  have hl := (abs_nonneg _).trans (hx (Stress.Fixed.exterior 0))
  obtain ⟨Z,hz,he⟩ := h
  have hZ := (he (Classical.arbitrary I)).right
  refine ⟨rank ν Y V c Z,fun σ => ?_,fun i => ?_⟩
  · simp only [rank,Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul hc (pair_bound ν hU.right hZ hu hz)
      (abs_nonneg _) (by norm_num)) (hx σ) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hm := (hU.mul (he i) (disjoint_compl_left)).integral
  simp only [rank]
  rw [show (∫ σ, U σ * f i σ ∂ν.toMeasure) = ∫ σ, V σ * Z σ ∂ν.toMeasure from hm]
  exact hX.smul _

theorem Opened.rank_term (h : Opened ν P v f K) (hX : Exchange ν P X Y)
    (hU : Exchange ν Pᶜ U V) (hx : ∀ σ, |Y σ| ≤ L) (hu : ∀ σ, |V σ| ≤ L)
    (hc : |c| ≤ 2) :
    Opened ν P v (fun i => rank ν X U c (f i)) (2*L^2*K) := by
  have hk := h.pos
  have hl := (abs_nonneg _).trans (hx (Stress.Fixed.exterior 0))
  refine ⟨by positivity,fun _ => hX.left.smul _,fun _ _ _ e => congrArg (_ * ·) (hX.source e),?_⟩
  intro Z M hm hz hb hs
  have hZ : IsBoundedObservable Z := ⟨hz,M,hb⟩
  let w := c * ∫ σ, Y σ * Z σ ∂ν.toMeasure
  have hw : |w| ≤ 2*(L*M) := by
    unfold w
    rw [abs_mul]
    exact mul_le_mul hc (pair_bound ν hX.right hZ hx hb) (abs_nonneg _) (by norm_num)
  obtain ⟨W,hw₁,hw₂,hw₃⟩ := h.dual V L hl hU.right.1 hu hU.image
  refine ⟨w • W,measurable_const.mul hw₁,fun σ => ?_,fun i => ?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul hw (hw₂ σ) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hh := hU.equal _ (h.raw i) (by rw [compl_compl]; exact h.localizes i)
  simp only [rank,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm (v i _) w,integral_const_mul]
  rw [hX.equal Z hZ hs,hh,← hw₃ i]
  simp only [mul_comm (V _) (f i _)]
  unfold w
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
