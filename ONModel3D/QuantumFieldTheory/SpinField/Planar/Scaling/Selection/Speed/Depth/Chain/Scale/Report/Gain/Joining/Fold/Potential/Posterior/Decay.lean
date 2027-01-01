module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Scale

/-! Uniform norms and exponential localization for the entire real test operator, including order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000


theorem estimate (h : Update.Ring.Physical ν η) (m d k : ℕ) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ R : ℕ,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p q : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hp : ∀ S x, 0 < entries p S x) (_hq : ∀ S x, 0 < entries q S x)
      {H : Layers A} {D : ℝ}, Step ν hc p q η → 0 < D → Decays p (input d k) δ D H →
      ∀ {n N : ℕ} (hn : n ≤ N) (f : Test A n),
        normAt q k (posterior hc hp N d H (lift hn f)) ≤
          D^d * (C*(1+n)^(3*d)*normAt p (input d k) f) ∧
        ∀ {M : ℕ}, R ≤ M → ∀ (hs : M ≤ N), span d*n ≤ M → ∀ hm : n ≤ M,
          normAt q k (posterior hc hp N d H (lift hn f) -
            lift hs (posterior hc hp M d H (lift hm f))) ≤
            D^d * (C*exp (-(c*M))*normAt p (input d k) f) := by
  obtain ⟨c,hc',C,hC,R,hb⟩ := Update.Dual.result h m d k 0 hk hδ one_pos
  have h₀ := Reverse.mass_nonneg 0 c
  refine ⟨c,hc',C+Reverse.mass 0 c,by positivity,R,?_⟩
  intro A _ _ _ _ p q K hc hp hq H D ht hD hh n N hn f
  have hs : Decays p (input d k) δ 1 (D⁻¹ • H) := by
    simpa only [abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using hh.scale D⁻¹
  constructor
  · rw [norm_restore hc hp H d q hk hD]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos hD _).le
    obtain ⟨F,hF,he⟩ := norming q hk (posterior hc hp N d (D⁻¹ • H) (lift hn f))
    have hu := (hb hc hp hq ht hs hF zero_le_one).1 n hn f
    rw [reading_apply,he,abs_of_nonneg (Reverse.normAt_nonneg ..),one_mul,zero_add] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right h₀) (by positivity)) (Reverse.normAt_nonneg ..))
  intro M hM hMN hspan hm
  rw [← Reverse.lift_lift hm hMN,difference_restore hc hp H d q hk hD]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos hD _).le
  obtain ⟨F,hF,he⟩ := norming q hk (posterior hc hp N d (D⁻¹ • H) (lift hMN (lift hm f)) -
    lift hMN (posterior hc hp M d (D⁻¹ • H) (lift hm f)))
  have hu := (hb hc hp hq ht hs hF zero_le_one).2 M hM hMN n hspan hm f
  rw [reading_apply,← Reverse.lift_lift hm hMN,← map_sub,he,
    abs_of_nonneg (Reverse.normAt_nonneg ..),one_mul,pow_zero,one_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hC.le) (Real.exp_pos _).le) (Reverse.normAt_nonneg ..))

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
