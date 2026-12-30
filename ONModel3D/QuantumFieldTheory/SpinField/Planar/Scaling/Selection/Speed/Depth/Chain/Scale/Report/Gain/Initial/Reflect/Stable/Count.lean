module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stable.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Crowd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The stationary side of the separated bad-site count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference
open Recovery.Letter (Word)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q P : Letters A} {m n R K t : ℕ} {θ δ d c J s b : ℝ} {T : Word A m → ℝ}

theorem failure_product (P p q : Letters A) (T : Word A m → ℝ) (θ δ : ℝ) (I : Finset Site) :
    P.toMeasure.real (⋂ i ∈ I, cylinder (moveBox i (box m)) (Clump.badAt p q m T θ δ i)) =
      expect P (fun w => ∏ i ∈ I, failure p q T θ δ (Reference.shift i w)) := by
  let E := fun i => cylinder (α := fun _ : Site => A) (moveBox i (box m))
    (Clump.badAt p q m T θ δ i)
  have he (i : Site) (w : Site → A) :
      failure p q T θ δ (Reference.shift i w) = if w ∈ E i then 1 else 0 := by
    unfold failure
    refine flag_congr ?_
    simp only [badPoint,Function.comp_apply,spot_shift,add_zero]
    rfl
  have hm : MeasurableSet (⋂ i ∈ I, E i) := I.finite_toSet.measurableSet_biInter
    fun i _ => (Set.toFinite (Clump.badAt p q m T θ δ i)).measurableSet.preimage (measurable_restrict _)
  have h (w : Site → A) : (∏ i ∈ I, failure p q T θ δ (Reference.shift i w)) =
      (⋂ i ∈ I, E i).indicator (fun _ => (1:ℝ)) w := by
    by_cases hw : w ∈ ⋂ i ∈ I, E i
    · rw [Set.indicator_of_mem hw]
      exact prod_eq_one fun i hi => (he i w).trans (ite_eq_left (Set.mem_iInter₂.mp hw i hi))
    · rw [Set.indicator_of_notMem hw]
      simp only [Set.mem_iInter,not_forall] at hw
      obtain ⟨i,hi,hw⟩ := hw
      exact prod_eq_zero hi ((he i w).trans (ite_eq_right hw))
  unfold expect
  simp_rw [h]
  rw [integral_indicator hm,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]

theorem Separated.crowd_bound [Nonempty A] (h : Separated P d c J) (h₀ : Rare P p q T θ d)
    (hr : n+m ≤ R) (ht : m ≤ t) (hv : (m:ℝ)+1 ≤ d^c*t) (hs : 2*(t:ℝ) < s)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hJ : d^J ≤ b^K/2)
    (hd : 2*d^(3/8:ℝ) ≤ b/2) :
    chance P (box R) (crowd p q T θ (Real.sqrt d) n K s) ≤
      (((box n).card:ℝ)*b)^K := by
  rw [chance_real,crowd_eq hr]
  refine Clump.crowded_bound _ hb (fun I _ hI hsep => ?_)
  rw [failure_product,← hI]
  have hf : Reads (box m) (failure p q T θ (Real.sqrt d)) := failure_reads
  refine h.selection (f := fun i => failure p q T θ (Real.sqrt d) ∘ Reference.shift i)
    ht hv hb hb' (by rwa [hI]) (fun i _ => hf.shift i) (fun i _ => ?_)
    (fun _ hi _ hj he => hs.trans_le (hsep hi hj he))
  exact (mul_le_mul_of_nonneg_left (h₀.failure_mean i) zero_le_two).trans hd

theorem stationary_crowded (D : ℝ) :
    ∃ ε > (0:ℝ), ε ≤ 1/2 ∧ ∀ {d : ℝ}, 0 < d → d ≤ ε →
    ∀ {K : ℕ} {J : ℝ}, (K:ℝ)+1 ≤ J →
      d^J ≤ (d^(1/6:ℝ))^K/2 ∧ 2*d^(3/8:ℝ) ≤ d^(1/6:ℝ)/2 ∧
      ∀ N : ℝ, 0 ≤ N → N ≤ D*d^(-(1/10:ℝ)) → (N*d^(1/6:ℝ))^K ≤ d^((K:ℝ)/20) := by
  obtain ⟨ε,hε,_,h⟩ := absorb_power D (1/20) (-(1/10)+1/6) (by norm_num)
  obtain ⟨γ,hγ,_,h'⟩ := absorb_power 4 (1/6) (3/8) (by norm_num)
  refine ⟨min (1/2) (min ε γ),by positivity,min_le_left _ _,?_⟩
  intro d hd hd' K J hJ
  obtain ⟨hd₂,he⟩ := le_min_iff.mp hd'
  obtain ⟨hdε,hdγ⟩ := le_min_iff.mp he
  have hd₁ := hd₂.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  refine ⟨?_,by linarith only [h' _ hd hdγ],?_⟩
  · rw [← Real.rpow_mul_natCast hd.le]
    refine (Real.rpow_le_rpow_of_exponent_ge hd hd₁
      (show (1/6:ℝ)*K+1 ≤ J by linarith only [hJ,Nat.cast_nonneg (α := ℝ) K])).trans ?_
    rw [Real.rpow_add hd,Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left hd₂ (Real.rpow_nonneg hd.le ((1/6:ℝ)*K))]
  intro N hN hD
  rw [show (K:ℝ)/20 = (1/20:ℝ)*K by ring,Real.rpow_mul_natCast hd.le]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hd.le _)).trans ?_
  rw [mul_assoc,← Real.rpow_add hd]
  exact h _ hd hdε

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
