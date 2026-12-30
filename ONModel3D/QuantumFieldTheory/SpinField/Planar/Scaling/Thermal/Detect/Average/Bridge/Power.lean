module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Precision
import Mathlib.Tactic.GCongr

/-! One fixed ordinary-avoidance exponent suffices for all panels
beneath the precision cap, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge

section

variable {β : ℝ}

noncomputable section

open Filter MeasureTheory
open Ramp
open Window.Prediction (Profile)
variable {C D T M N H K P Q ν : ℝ} {m : ℕ}

theorem powers_exact {μ : ProbabilityMeasure (SpinConfiguration 2)} (a : Calibration β μ D C ν)
    (p q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∃ (m : ℕ) (H : ℝ), 1 ≤ H ∧ Scale D C ν N (N^(96*p)) m ∧
      loss C D (N^(96*p)) m H (K / N^(exponent p q)) (N^q) ≤ 1 / N^(degree p q) := by
  have hp := a.tolerance_pos
  filter_upwards [eventually_ge_atTop (5000:ℝ),eventually_ge_atTop D,eventually_ge_atTop C,
    eventually_ge_atTop Critical.pointDecayConstant,eventually_ge_atTop (1 / Prediction.Profile.tolerance C ν),
    eventually_ge_atTop K] with N hn hd hc hb he hk'
  let T := N^(degree p q)
  have hn' : 1 ≤ N := by linarith only [hn]
  have hnt : N ≤ T := le_self_pow₀ hn' (by unfold degree; omega)
  have ht := hn.trans hnt
  have hm : N^(96*p) ≤ T := pow_le_pow_right₀ hn' (by unfold degree; omega)
  have hq : N^q ≤ T := pow_le_pow_right₀ hn' (by unfold degree; omega)
  have hct := hc.trans hnt
  have hdt := hd.trans hnt
  have ha := zero_le_one.trans a.one
  have hu := zero_le_one.trans a.constant
  have hv : 1 ≤ Prediction.Profile.tolerance C ν * T := (div_le_iff₀' hp).mp (he.trans hnt)
  obtain ⟨m,hm',hs⟩ := Scale.choose ht hn' hnt hu hct ha hdt (by positivity) hm (hb.trans hnt) hv
  have hkp : K / N^(exponent p q) ≤ T / T^6000 := by
    rw [exponent,pow_mul]
    exact div_le_div_of_nonneg_right (hk'.trans hnt) (by positivity)
  refine ⟨m,T^200,one_le_pow₀ (hn'.trans hnt),hm',?_⟩
  exact Scale.discount ht (by positivity) hq (by positivity) hkp
    (Scale.charge ht hu hct ha hdt (by positivity) hm hs)

/-- Failure probability at one preassigned power yields any
fixed target power of the averaged entropy. The choice of exponent
is independent of the lattice radius and of the sampled plan. -/
theorem powers_order {μ : ProbabilityMeasure (SpinConfiguration 2)} (a : Calibration β μ D C ν)
    (p q k : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∃ (m : ℕ) (H : ℝ), 1 ≤ H ∧ Scale D C ν N (N^(96*p)) m ∧
      loss C D (N^(96*p)) m H (K / N^(exponent p (q+k))) (N^q) ≤ 1 / N^k := by
  filter_upwards [powers_exact a p (q+k) hk] with N h
  obtain ⟨m,H,hh,s,he⟩ := h
  have hn := s.large
  have hq := pow_le_pow_right₀ hn (show q ≤ q+k by omega)
  have hd := pow_le_pow_right₀ hn (show k ≤ degree p (q+k) by unfold degree; omega)
  refine ⟨m,H,hh,s,le_trans ?_ (he.trans (div_le_div_of_nonneg_left zero_le_one
    (by positivity) hd))⟩
  unfold loss
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (zero_le_one.trans hh))) ?_
  · exact pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by norm_num))) _
  unfold cost
  positivity

end

end

section

variable {β : ℝ}

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Ramp.White (Tag labels)
open Ramp (Panel)
open UniqueCFT.Entropy (cmi)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H N M T D C ν P Q X : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}

variable [Coupling β] in
/-- The common probability space can choose both auxiliary
panels as well as the base labels and the exact record. -/
theorem finite_mean (a : Calibration β μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hmass : (r:ℝ) * Thermal.m β ≤ 1) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (σ : SpinConfiguration 2) (hx : 0 < X) (hp : T / X ≤ M / NonGaussian.boxSum μ r)
    (L R : Ω → Ramp.Panel) (Y : Ω → Finset Ramp.White.Tag) (A : Ω → Finset Site)
    (hl : ∀ t, (L t).Fits g.left.band T) (hu : ∀ t, (R t).Fits g.right.band T)
    (hv : ∀ t, Limited (Y t) T)
    (h₁ : ∀ t, Disjoint (Y t) (tags (L t))) (h₂ : ∀ t, Disjoint (Y t) (tags (R t)))
    (hs : ∀ t, A t ⊆ Λ) (hd : ∀ t, ∀ j ∈ Y t, j.1 ∈ Λ)
    (ht : move c (box (4*r)) ⊆ Λ) (hh : 1 ≤ H)
    (ho : ∀ t, ∃ K : Finset (Site × Site), A t = K.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect ∧ (K.card : ℝ) ≤ Q)
    (hP : 0 ≤ P) (w : Mean β μ ρ g.left.band g.right.band A Λ r P)
    (hi : Integrable (fun t => cmi (Ramp.White.H (volumeLaw β Λ 0 σ) X)
      (L t).read (Ramp.White.labels (A t) (Y t)) (R t).read) ρ.toMeasure) :
    (∫ t, cmi (Ramp.White.H (volumeLaw β Λ 0 σ) X)
      (L t).read (Ramp.White.labels (A t) (Y t)) (R t).read ∂ρ.toMeasure) ≤ loss C D M m H P Q := by
  refine sampled_miss C D M m hh hP w hi fun t => ?_
  refine (finite_cross_scaled a s g hmass hw hr σ hx hp (hl t) (hu t) (hv t) (h₁ t) (h₂ t)
    (hs t) (hd t) ht hh (ho t)).trans ?_
  exact control_subset (hl t).1 (hu t).1 hh fun x y => (miss_bounds a.free _ x y _).1

end

section

variable {β : ℝ}

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)
open Ramp (Panel Rate Ready)
open Ramp.White (Tag labels)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open UniqueCFT.Entropy (cmi)

variable {C D ν K : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}

/-- A prescribed inverse power for the two-panel information on
a finite free graph. All reported prices are in the given common
unit X, which can differ from the side-band susceptibility. -/
theorem finite_decay (a : Calibrated D C ν) (p q k : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
      Row β μ → ∀ {c : Site} {r : ℕ} {J Λ : Finset Site} (g : Ramp.Gap c r J),
      (r:ℝ) * Thermal.m β ≤ 1 → 1 / g.width ≤ N → 8*N ≤ r → ∀ (σ : SpinConfiguration 2) {X T : ℝ},
      0 < X → T / X ≤ N^(96*p) / NonGaussian.boxSum μ r →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω) (L R : Ω → Ramp.Panel)
        (Y : Ω → Finset Ramp.White.Tag) (A : Ω → Finset Site),
      (∀ t, (L t).Fits g.left.band T) → (∀ t, (R t).Fits g.right.band T) →
      (∀ t, Limited (Y t) T) →
      (∀ t, Disjoint (Y t) (tags (L t))) → (∀ t, Disjoint (Y t) (tags (R t))) →
      (∀ t, A t ⊆ Λ) → (∀ t, ∀ j ∈ Y t, j.1 ∈ Λ) → move c (box (4*r)) ⊆ Λ →
      (∀ t, ∃ B : Finset (Site × Site), A t = B.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect ∧ (B.card : ℝ) ≤ N^q) →
      Mean β μ ρ g.left.band g.right.band A Λ r (K / N^(exponent p (q+k))) →
      Integrable (fun t => cmi (Ramp.White.H (volumeLaw β Λ 0 σ) X)
        (L t).read (Ramp.White.labels (A t) (Y t)) (R t).read) ρ.toMeasure →
      (∫ t, cmi (Ramp.White.H (volumeLaw β Λ 0 σ) X)
        (L t).read (Ramp.White.labels (A t) (Y t)) (R t).read ∂ρ.toMeasure) ≤ 1 / N^k := by
  filter_upwards [powers_order a.base p q k hk] with N hN
  obtain ⟨m,H,hh,s,he⟩ := hN
  intro β μ _ hμ c r J Λ g hmass hw hr σ X T hx hp Ω inst ρ L R Y A hl hu hv h₁ h₂ hs hd ht ho w hi
  have hn := s.large
  exact (finite_mean (a β μ hμ) s g hmass hw hr σ hx hp L R Y A hl hu hv h₁ h₂ hs hd ht hh ho
    (by positivity) w hi).trans he

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge
end
