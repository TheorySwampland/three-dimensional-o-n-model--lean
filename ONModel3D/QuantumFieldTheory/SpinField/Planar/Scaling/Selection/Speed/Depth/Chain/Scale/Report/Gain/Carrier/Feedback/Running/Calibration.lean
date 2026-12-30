module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Polynomial
import Mathlib.Tactic.Positivity

/-! The finite-word calibration used on the left can be checked
independently of the underlying lattice realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative

open Finset MeasureTheory NonGaussian Reference
open Meet.Reading (project positive)
open Meet.Taylor (table direction)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {k m n : ℕ} {d D δ κ : ℝ} {f : ∀ r, Word A r → ℝ}

structure Calibrated (p : Letters A) (k : ℕ) (d D : ℝ) (f : ∀ r, Word A r → ℝ) : Prop where
  decays : Decays p (2*k) d D f
  tail : ∀ (h : ∀ W x, 0 < entries p W x) (m n : ℕ), 3*m ≤ 2*n → 4 ≤ n →
    (table p h (box n)).mean (fun y => |deviation p m n f y|^k) ≤ D*exp (-(d*n))

theorem Calibrated.mono {c C : ℝ} (h : Calibrated p k d D f) (hd : c ≤ d) (hD : D ≤ C) :
    Calibrated p k c C f := by
  refine ⟨h.decays.mono le_rfl hd hD,fun hpos m n hm hn => (h.tail hpos m n hm hn).trans ?_⟩
  exact mul_le_mul hD (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)))) (Real.exp_pos _).le
    (h.decays.nonneg.trans hD)

structure Budget (k : ℕ) (d D : ℝ) (t : ℕ) (p : ℕ → Letters A)
    (f : ℕ → ∀ r, Word A r → ℝ) : Prop where
  homogeneous : ∀ i, Homogeneous (p i)
  calibrated : ∀ i < t, Calibrated (p i) k d D (f i)

theorem calibrated_of_seen {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ κ : ℝ, 0 < κ → ∀ k : ℕ, 0 < k →
    ∀ d > (0:ℝ), ∀ D > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} (_ : Lower p κ) (h : Homogeneous p) {f : ∀ r, Word A r → ℝ},
      Seen ν η p → Potential h f → Decays p (2*k) d D f → Calibrated p k c C f := by
  obtain ⟨η,hη,h⟩ := potential_weight hν
  refine ⟨η,hη,?_⟩
  intro κ hκ k hk d hd D hD
  obtain ⟨_,_,_,M,hM,c,hc,hw⟩ := h κ hκ k hk d hd D hD
  refine ⟨min d c,lt_min hd hc,max D M,hD.trans_le (le_max_left _ _),?_⟩
  intro A _ _ _ p hp h f hv hf hf'
  obtain ⟨_,P,ha,hs⟩ := hv
  refine ⟨hf'.mono le_rfl (min_le_left _ _) (le_max_left _ _),?_⟩
  intro hpos m n hm hn
  exact (hw hp h P ha hs hm hn f hf hf').2.trans
    (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))))
      (Real.exp_pos _).le (hM.le.trans (le_max_right _ _)))

theorem boundary_polynomial (hκ : 0 < κ) (hk : 0 < k) (hd : 0 < d) (hD : 0 < D) :
    ∃ B > (0:ℝ), ∃ b : ℕ,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} (hp : Lower p κ) (_ : Homogeneous p) {m n : ℕ} {f : ∀ r, Word A r → ℝ},
      3*m ≤ 2*n → Decays p (2*k) d D f →
      (table p (positive hp hκ) (box n \ box m)).mean
        (fun z => |boundary p (box n) (box m) (energy f n) z|^(2*k)) ≤ B*(1+(n:ℝ))^b := by
  obtain ⟨C,hC,hb⟩ := layer_budget hd
  obtain ⟨D',hD',_,_,hcost⟩ := energy_rate k hk hC hD hd
  obtain ⟨B,hDB,b,hpoly⟩ := remainder_cost hκ hD' (6*k) (2*k)
  refine ⟨B,hD'.trans_le hDB,b,?_⟩
  intro A _ _ _ p hp h m n f hm hf
  have hmn : m ≤ n := by omega
  obtain ⟨he,_,_⟩ := hb h (show 2 ≤ 2*k by omega) hD hf hmn
  have hF : (table p (positive hp hκ) (box n)).mean (fun y => |energy f n y|^(2*k)) ≤
      D'*(1+(n:ℝ))^(6*k) := by
    rw [word_moment (positive hp hκ) _ _ (show 0 < 2*k by omega),expand_energy h f n]
    exact (pow_le_pow_left₀ lpNorm_nonneg he _).trans (hcost n).1
  exact (boundary_moment (positive hp hκ) (box n) (box m) (show 0 < 2*k by omega) _).trans
    (hpoly hp hmn _ hF).1

theorem compare_calibrated (hκ : 0 < κ) (hk : 0 < k) (hd : 0 < d) (hD : 0 < D) :
    ∃ B > (0:ℝ), ∃ b : ℕ, ∀ J a : ℕ, 0 < J → ∃ C > (0:ℝ), ∃ e : ℕ,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p q : Letters A} (_ : Lower p κ) (hq : Lower q κ)
      (_ : Homogeneous p) (_ : Homogeneous q) {m n : ℕ} {δ : ℝ}
      {f g : ∀ r, Word A r → ℝ},
      3*m ≤ 2*n → 4 ≤ n → Calibrated p k d D f → Calibrated q k d D g →
      distance (2*J) a p q ≤ δ → δ ≤ 1 →
      Meet.Mixing.second q (box n \ box m) (wall p q m n f g) ≤ B*(1+(n:ℝ))^b ∧
      (table q (positive hq hκ) (box n)).mean (fun x =>
        |direction p q (box n) x - wall p q m n f g (project sdiff_subset x) -
          energy (variation p q f g) n x|^k) ≤ C*(1+(n:ℝ))^e*(δ^J + exp (-(d*n))) := by
  obtain ⟨B,hB,b,hb⟩ := boundary_polynomial hκ hk hd hD
  refine ⟨4+6*B+1,by positivity,b,?_⟩
  intro J a hJ
  obtain ⟨C,hC,e,hc'⟩ := cost_bound hD hB hD κ d k J a b
  refine ⟨C,hC,e,?_⟩
  intro A _ _ _ p q hp hq hP hQ m n δ f g hm hn hf hg hδ hδ'
  have h₁ := hb hp hP hm hf.decays
  have h₃ := hb hq hQ hm hg.decays
  exact ⟨wall_bound (positive hp hκ) (positive hq hκ) hk hB h₁ h₃,
    (compare hκ hp hq hP hQ hd hf.decays hk hJ hδ (g := g) h₁
      (hf.tail _ m n hm hn) (hg.tail _ m n hm hn)).trans
      (hc' n ((distance_nonneg (2*J) a p q).trans hδ) hδ')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative
end
