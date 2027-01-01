module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Panel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Separate the local mass coefficient from the weaker absolute price of the exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P : Panel (↥V → A)} {l : ℕ} {H K H' K' δ : ℝ} {f : P.I → Direction}

theorem test_le {k : ℕ} (hl : l ≤ k) (r : ℝ) (v : Direction) :
    testNorm l r v ≤ testNorm k r v := by
  rw [testNorm,radius_eq,radius_eq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hl)) fun _ _ _ =>
    mul_nonneg (apply_nonneg ..) (by positivity)

theorem zero_test (r : ℝ) (v : Direction) :
    testNorm 0 r v = |coeff 0 v| := by
  rw [testNorm,radius_eq,sum_range_one,pow_zero,mul_one,realNorm_eq]

structure Rated (S : System (↥V → A) κ) (d : Fee κ) (P : Panel (↥V → A))
    (O : (↥V → A) → Direction) (l : ℕ) (K H : ℝ) : Prop where
  order : l ≤ d.k
  local_nonneg : 0 ≤ K
  guard : Guard d.k d.r P.regionᶜ O H
  report_bound : ∀ (f : P.I → Direction) (m : ℕ), m ≤ d.m →
    (∀ i, testNorm d.k d.r (f i) ≤ d.B^m) →
      testNorm l d.r (S.law.law (O * report P.kernel f)) ≤
        K*P.charge.mass d.k d.r f + H*d.ξ

namespace Rated

variable (h : Rated S d P O l K H)
include h

theorem apply (hm : m ≤ d.m) (hf : P.Tracked S d m X f) :
    testNorm l d.r (S.law.law (O*X)) ≤ K*P.charge.mass d.k d.r f + 2*H*d.ξ := by
  have he := hf.link.test disjoint_compl_right h.guard
  rw [mul_comm X,mul_comm (report P.kernel f)] at he
  have ht := (test_le h.order _ _).trans
    (he.trans (mul_le_mul_of_nonneg_right (d.prediction hm) h.guard.nonneg))
  have hu := map_add_le_add (testNorm l d.r)
    (S.law.law (O*X) - S.law.law (O*report P.kernel f)) (S.law.law (O*report P.kernel f))
  rw [sub_add_cancel] at hu
  exact hu.trans ((add_le_add ht (h.report_bound f m hm hf.bound)).trans_eq (by ring))

theorem sub {O' : (↥V → A) → Direction} (h' : Rated S d P O' l K' H') :
    Rated S d P (O-O') l (K+K') (H+H') := by
  refine ⟨h.order,add_nonneg h.local_nonneg h'.local_nonneg,h.guard.sub h'.guard,?_⟩
  intro g n hn hg
  have he (F G : (↥V → A) → Direction) :
      S.law.law (F-G) = S.law.law F - S.law.law G := by
    simp only [Model.law,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [sub_mul,he]
  exact (map_sub_le_add ..).trans ((add_le_add (h.report_bound g n hn hg)
    (h'.report_bound g n hn hg)).trans_eq (by ring))

end Rated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
