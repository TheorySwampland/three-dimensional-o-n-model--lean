module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Belt.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Belt.Count
import Mathlib.Tactic.Linarith

/-! A uniform estimate on one separating strip gives both
directions of prediction with the same annular signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Screen (ByPanel)
open Finset

def Stripe (ν : ProbabilityMeasure Ω) (X : ℝ) (r : ℕ) (s M u : ℝ) : Prop :=
  ∀ a b : ℝ, 1 ≤ a → b ≤ 2 → u^8 ≤ b-a →
    ∀ L R : Ramp.Panel, L.Fits (Ramp.ball 0 r a) M →
      R.Fits (Ramp.ball 0 r 2 \ Ramp.ball 0 r b) M →
      let Y := Belt.table s (Ramp.ball 0 r b \ Ramp.ball 0 r a)
      Exposes ν X L R Y (4*u) (u^2) ∧ Exposes ν X R L Y (4*u) (u^2)

variable {ν : ProbabilityMeasure Ω} {X s M u : ℝ} {L R : Ramp.Panel} {r k : ℕ}

private theorem assemble (V : Finset Site) (P B : ℕ → Finset Site) (hd : Disjoint L.support V)
    (he : P k = V) (hs : ∀ j < k, P (j+1) = P j ∪ B j)
    (ha : ∀ j < k, Disjoint (P j) (B j)) (hk : 1 < k * (u^2)^2)
    (h : ∀ j < k, Exposes ν X (Belt.extend L s (P j)) R (Belt.table s (B j)) (4*u) (u^2)) :
    ByPanel ν X (Belt.table s V) R L (2*(4*u)) := by
  let A j := Belt.table s (P j)
  let E j := Belt.table s (B j)
  let W j := Belt.extend L s (P j)
  have hp (j : ℕ) (hj : j ≤ k) : P j ⊆ V := by
    rw [← he]
    suffices ∀ i, j ≤ i → i ≤ k → P j ⊆ P i from this k hj le_rfl
    intro i hji
    induction i, hji using Nat.le_induction with
    | base => exact fun _ => Subset.refl _
    | succ n _ ih =>
      intro hnk
      rw [hs n hnk]
      exact (ih (by omega)).trans subset_union_left
  have hq : Sequence ν X L R (Belt.table s V) (4*u) (u^2) k A E W := by
    refine ⟨fun j hj => Belt.table_part s (hp j hj),ha,
      fun j hj => Belt.table_part s ?_,fun j hj => Belt.table_part s ?_,
      fun j _ => Belt.extend_left L s (P j),fun j hj => Belt.extend_right s
        (hd.mono_right (hp j hj.le)),h⟩
    · rw [hs j hj]
      exact subset_union_left
    · rw [hs j hj]
      exact subset_union_right
  exact hq.byPanel (sq_nonneg _) le_rfl hk

private theorem fit {U V : Finset Site} (hl : L.Fits U M) (h : U ⊆ V) :
    L.Fits V M := ⟨hl.1.trans h,hl.2⟩

theorem Stripe.both (h : Stripe ν X r s M u)
    (g : Ramp.Gap 0 r ∅) (hl : L.Fits g.left.band M) (hr : R.Fits g.right.band M)
    (hs : s ∈ Set.Icc 0 M) (hu : 0 < u) (hk : 0 < k)
    (hw : 2*(k:ℝ)*u^8 ≤ g.width) (ht : 1 < k * (u^2)^2) :
    ByPanel ν X (Belt.table s g.middle) L R (2*(4*u)) ∧
    ByPanel ν X (Belt.table s g.middle) R L (2*(4*u)) := by
  obtain ⟨a,h₀,h₁,ha,hw'⟩ := Belt.exists g hk (pow_pos hu 8) hw
  have hlo (j : ℕ) : 1 ≤ a j :=
    g.one.trans (g.first.le.trans (h₀.symm.trans_le (ha (Nat.zero_le j))))
  have hhi (j : ℕ) (hj : j ≤ k) : a j ≤ 2 :=
    (ha hj).trans (h₁.trans_le (g.third.le.trans g.two))
  have he : g.right.band ⊆ Ramp.ball 0 r 2 :=
    sdiff_subset.trans (Ramp.ball_mono g.two)
  constructor
  · refine assemble g.middle (Belt.suffix r a k)
      (fun j => Belt.strip r a (k-(j+1)))
      ((Belt.disjoint_right g).mono_left hr.1)
      (Belt.suffix_end g h₀ h₁) (fun _ hj => Belt.suffix_succ r ha hj)
      (fun _ hj => Belt.suffix_disjoint r a hj) ht ?_
    intro j hj
    have him : k-(j+1)+1 = k-j := by omega
    have hu' : g.right.band ∪ Belt.suffix r a k j ⊆ Ramp.ball 0 r 2 :=
      union_subset he (sdiff_subset.trans (Ramp.ball_mono (hhi k le_rfl)))
    have hdis := Belt.suffix_right g h₀ h₁ ha hj.le
    rw [← him] at hdis
    exact (h _ _ (hlo (k-(j+1))) (hhi (k-(j+1)+1) (by omega)) (hw' (k-(j+1)) (by omega))
      _ _ (fit hl (Belt.suffix_left g h₀ h₁ ha hj))
      (fit (Belt.extend_pair hr hs _) (subset_sdiff.mpr ⟨hu',hdis⟩))).2
  · refine assemble g.middle (Belt.prefix r a) (Belt.strip r a)
      ((Belt.disjoint_left g).mono_left hl.1)
      (Belt.prefix_end g h₀ h₁) (fun j _ => Belt.prefix_succ r ha j)
      (fun j _ => Belt.prefix_disjoint r a j) ht ?_
    intro j hj
    exact (h _ _ (hlo j) (hhi _ hj) (hw' _ hj) _ _
      (fit (Belt.extend_pair hl hs _) (Belt.prefix_left g h₀ h₁ ha hj.le))
      (fit hr (subset_sdiff.mpr ⟨he,Belt.prefix_right g h₀ h₁ ha hj⟩))).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
