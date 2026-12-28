module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Reserve

/-! From the single-shoulder inequality to the cost on a compact
time window. The strip rate is bounded globally by its late bound and
the elementary nonnegativity of the finite-width rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open Window.Pulse
open Potential.Radial (armDifference shortfall)
open Front (core mask mask_valid core_mask)

variable {S : Finset Sweep.Site → ℝ} {g : ℝ → ℝ → ℝ} {b : ℕ → ℝ}
    {M B a C : ℝ} {U : ℕ → ℝ → ℝ}

theorem strip_bound (hs : StripEntropy S M)
    (h : ∀ᶠ t in atTop, Tube.reading S t ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Tube.reading S t ≤ C := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨max B (exp T * |stripCeiling S|),le_max_of_le_right (by positivity),?_⟩
  intro t
  rcases le_total T t with ht | ht
  · exact le_max_of_le_left (hT t ht)
  have hu := stripRate_nonneg hs.submod hs.translate hs.nonneg hs.site
    (mul_pos two_pos (exp_pos t)).le
  apply le_max_of_le_right
  have hm : stripGap S (2*exp t) ≤ |stripCeiling S| :=
    (sub_le_self _ hu).trans (le_abs_self _)
  exact (mul_le_mul_of_nonneg_left hm (exp_pos t).le).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht) (abs_nonneg _))

/-- The mask used here has a hard cut at half the tested angle. -/
def Leakage (S : Finset Sweep.Site → ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop, ∀ t,
    (∫ s in Potential.band k, loss S (b j/2) (length (b j)) (t+s)) ≤
      D * b j ^ (1/32:ℝ)

structure Shoulder (S : Finset Sweep.Site → ℝ) (g : ℝ → ℝ → ℝ)
    (b : ℕ → ℝ) (U : ℕ → ℝ → ℝ) : Prop where
  nonneg : ∀ j t, 0 ≤ U j t
  localCost : ∀ j t k, IntegrableOn (fun s => U j (t+s)) (Potential.band k)
  sum : ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ, ∀ t,
    (∫ s in Potential.band k, ∑ j ∈ Finset.range m, U j (t+s)) ≤ D * (1 + log ((m:ℝ)+1))
  bound : ∀ᶠ j in atTop, ∀ t, slope S (b j/2) t ≤ g (b j) t +
    Tube.reading S t + b j * Tube.reading S t + 4 * U j t

theorem Shoulder.window (h : Shoulder S g b U) (hs : StripEntropy S M)
    (hC : 0 ≤ C) (hbound : ∀ t, Tube.reading S t ≤ C) {j : ℕ} (hb : 0 < b j)
    (hd : ∀ r, slope S (b j/2) r ≤ g (b j) r + Tube.reading S r +
      b j * Tube.reading S r + 4 * U j r) {k : ℕ} {t : ℝ}
    (hg : IntegrableOn (fun s => g (b j) (t+s)) (Potential.band k)) :
    (∫ s in Potential.band k, reserve S g (b j) (t+s)) ≤
      volume.real (Potential.band k) * (b j*C) +
        4 * (∫ s in Potential.band k, U j (t+s)) +
        ∫ s in Potential.band k, loss S (b j/2) (length (b j)) (t+s) := by
  have hi := (h.localCost j t k).const_mul (4:ℝ)
  have hc : IntegrableOn (fun _ => b j*C) (Potential.band k) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hl := loss_integrable hs (half_pos hb).le (length_pos hb) t k
  have he : (∫ s in Potential.band k, reserve S g (b j) (t+s)) ≤
      ∫ s in Potential.band k, b j*C + 4 * U j (t+s) +
        loss S (b j/2) (length (b j)) (t+s) := by
    refine setIntegral_mono_on (reserve_integrable hs hb hg) ((hc.add hi).add hl)
      measurableSet_Icc ?_
    intro s _
    apply add_le_add _ le_rfl
    apply max_le
    · linarith only [hd (t+s),mul_le_mul_of_nonneg_left (hbound (t+s)) hb.le]
    exact add_nonneg (mul_nonneg hb.le hC) (mul_nonneg (by norm_num) (h.nonneg _ _))
  have hci : IntegrableOn (fun s => b j*C + 4*U j (t+s)) (Potential.band k) := hc.add hi
  rw [integral_add hci hl,integral_add hc hi,setIntegral_const,smul_eq_mul,
    integral_const_mul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight
end
