module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Offset
import Mathlib.Tactic.Linarith

/-! # Signed and absolute costs before summing the single shoulder

The same comparison bounds the retained slope and the absolute value
of the free slope. Its angular debit stays explicit until the block
estimate can be used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M B E : ℝ} {g : ℝ → ℝ → ℝ}
    {b : ℕ → ℝ} {U : ℕ → ℝ → ℝ} {V W : ℕ → ℝ → ℝ → ℝ}

def Signed (S : Finset Sweep.Site → ℝ) (g : ℝ → ℝ → ℝ) (b : ℕ → ℝ)
    (U : ℕ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ t : ℝ,
    (∫ s in Potential.band k, slope S (b j/2) (t+s)) ≤
        C * ((j:ℝ)+1) + 4 * (∫ s in Potential.band k, U j (t+s)) ∧
    (∫ s in Potential.band k, |g (b j) (t+s)|) ≤
        C * ((j:ℝ)+1) + 8 * (∫ s in Potential.band k, U j (t+s))

theorem signed (hs : StripEntropy S M) (hb : Potential.Aperture b B)
    (hnn : ∀ j t, 0 ≤ U j t) (hi : ∀ j t k, IntegrableOn (fun s => U j (t+s)) (Potential.band k))
    (hu : ∀ᶠ j in atTop, ∀ t, slope S (b j/2) t ≤ g (b j) t +
      Tube.reading S t + b j * Tube.reading S t + 4 * U j t)
    (hv : Potential.Variation V (g ∘ b) W) (hw : ∀ j x y, 0 ≤ W j x y)
    (hl : Potential.Power.Linear V) (hx : ∀ᶠ t in atTop, Tube.reading S t ≤ E) :
    Signed S g b U := by
  obtain ⟨C, hC, hC'⟩ := charge_band hv hw hl
  obtain ⟨K,hK,hK'⟩ := strip_bound hs hx
  intro k
  let P := volume.real (Potential.band k) * (2*K)
  have hP : 0 ≤ P := mul_nonneg measureReal_nonneg (by positivity)
  refine ⟨C + 2*P,by positivity,?_⟩
  filter_upwards [hu,(hb.small.mono_right nhdsWithin_le_nhds).eventually_le_const
    zero_lt_one] with j hj hj' t
  have hp := (hb.valid j).1
  have hg : IntegrableOn (fun s => g (b j) (t+s)) (Potential.band k) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      ((neg_nonpos.mpr (Nat.cast_nonneg k)).trans (Nat.cast_nonneg k))).mp
        (hv.integrable j t _ _)
  have hprice (x : ℝ) : slope S (b j/2) x ≤ g (b j) x + (2*K + 4*U j x) := by
    have hle := (mul_le_mul_of_nonneg_left (hK' x) hp.le).trans
      (mul_le_of_le_one_left hK hj')
    linarith only [hle,hK' x,hj x]
  have pay (f : ℝ → ℝ) (a : ℝ) (hf : IntegrableOn f (Potential.band k))
      (he : ∀ s, f s ≤ g (b j) (t+s) + a * (2*K + 4*U j (t+s))) :
      (∫ s in Potential.band k, f s) ≤ C * ((j:ℝ)+1) +
        a * (P + 4 * ∫ s in Potential.band k, U j (t+s)) := by
    have ha : IntegrableOn (fun _ => 2*K) (Potential.band k) :=
      integrableOn_const measure_Icc_lt_top.ne
    have hr := (hi j t k).const_mul (4:ℝ)
    have hd := (ha.add hr).const_mul a
    have hh := integral_mono hf (hg.add hd) he
    rw [integral_add' hg hd,integral_const_mul,integral_add' ha hr,setIntegral_const,
      smul_eq_mul,integral_const_mul] at hh
    exact hh.trans (add_le_add (hC' j k t) le_rfl)
  have hz := mul_nonneg hP (Nat.cast_nonneg (α := ℝ) j)
  constructor
  · have he := pay _ 1 (slope_integrable hs (half_pos hp).le t k)
      (fun s => by rw [one_mul]; exact hprice _)
    linarith only [he,hz,hP]
  have he := pay _ 2 hg.abs (fun s => by
    have hn : 0 ≤ slope S (b j/2) (t+s) := by
      rw [slope_eq hs (half_pos hp).le]
      exact (front_law hs (half_pos hp).le _).slope_nonneg
    apply abs_le.mpr
    constructor <;> linarith only [hn,hprice (t+s),hK,hnn j (t+s)])
  linarith only [he,hz]

theorem Block.sample (h : Block S b U) (hs : StripEntropy S M)
    (hb : Potential.Aperture b B) (hu : ∀ j t, 0 ≤ U j t) (hd : Signed S g b U) :
    Sample S b := by
  apply h.sample_of_bound hs hb hu
  intro k
  obtain ⟨C,hC,hC'⟩ := hd k
  exact ⟨C,hC,hC'.mono fun _ hj t => (hj t).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
