module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mixing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mix.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic
import Mathlib.Tactic.Linarith

/-! The label indicators have nonnegative magnetic limits, and a rule
applied to convergent finite tables follows the combined reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Relay.Label (clip clip_nonneg clip_eq)
open Hole (Reading)
open NonGaussian (betaChi)
open scoped Topology

/-- The mean-square distance between a finite table and a reading. -/
def gap (F : Law.FunctionSpace) (b : ℕ → Reading) (p : Index) : ℝ :=
  ∑ w : Law.Words p, Law.mass p w * (F p w - (b p.1).wave p w)^2

theorem gap_nonneg (F : Law.FunctionSpace) (b : ℕ → Reading) (p : Index) : 0 ≤ gap F b p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (UniqueCFT.Entropy.weight_nonneg _ _) (sq_nonneg _)

theorem gap_mix {K : ℝ} {h : ℝ → ℝ → ℝ} (hh : Rule K h) {U : Filter ℕ} {F H : Law.FunctionSpace}
    {b c : ℕ → Reading} (hF : Tendsto (gap F b) (mesh U) (𝓝 0))
    (hH : Tendsto (gap H c) (mesh U) (𝓝 0)) :
    Tendsto (gap (fun p w => h (F p w) (H p w)) fun i => mix h hh.le_one (b i) (c i))
      (mesh U) (𝓝 0) := by
  have hs := (hF.sqrt.add hH.sqrt).const_mul K
  simp only [Real.sqrt_zero,add_zero,mul_zero] at hs
  refine squeeze_zero' (.of_forall fun _ => gap_nonneg _ _ _) ?_ hs
  filter_upwards [eventually_fit U b,eventually_fit U c] with p hb hc
  have hm (w : Law.Words p) : 0 ≤ Law.mass p w := UniqueCFT.Entropy.weight_nonneg _ _
  have h₁ : ∑ w : Law.Words p, Law.mass p w = 1 := UniqueCFT.Entropy.sum_weight _ _
  calc
    _ ≤ ∑ w : Law.Words p, K * (Law.mass p w * |F p w - (b p.1).wave p w| +
        Law.mass p w * |H p w - (c p.1).wave p w|) := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [mix_wave h hh.le_one _ _ hb hc]
      refine (mul_le_mul_of_nonneg_left (hh.modulus _ _ _ _) (hm w)).trans_eq ?_
      ring
    _ = K * (∑ w : Law.Words p, Law.mass p w * |F p w - (b p.1).wave p w| +
        ∑ w : Law.Words p, Law.mass p w * |H p w - (c p.1).wave p w|) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (sum_abs_le _ _ _ hm h₁) (sum_abs_le _ _ _ hm h₁)) hh.nonneg

theorem labels {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (u : I → ℕ → Reading) (f : I → Field 2 → ℝ),
      (∀ j, Reads ρ π G a U Y (u j) (f j) ∧ ∀ φ, 0 ≤ f j φ) ∧
      ∀ᶠ p in mesh U, ∃ g : Law.Words p → I,
        (∀ w v, rest (Law.bits a Y p) w = rest (Law.bits a Y p) v → g w = g v) ∧
        (∀ j w, (u j p.1).wave p w = if g w = j then 1 else 0) ∧
        defect (Scaling.Equator.Plane.data (Scaling.Equator.Plane.sample p.2.1))
          (Law.bits_le a X p) (Law.bits_le a Y p) g ≤ ε := by
  obtain ⟨I,finite,dec,u,hu',hmix⟩ := mixing r hν hS ha hl hn ht he hi hu hoX hbX hXY hε
  choose f hf using fun j => mem_reads (hu' j)
  let v (j : I) (i : ℕ) := mix (fun x _ => clip x) rule_clip.le_one (u j i) (u j i)
  refine ⟨I,finite,dec,v,fun j φ => clip (f j φ),
    fun j => ⟨(hf j).mix rule_clip r.mesh r.field (hf j),fun φ => clip_nonneg _⟩,?_⟩
  have hfit : ∀ᶠ p in mesh (U : Filter ℕ), ∀ j, (u j p.1).s ⊆ Patch.total p :=
    eventually_all.mpr fun j => eventually_fit U (u j)
  filter_upwards [hmix,hfit] with p hp hs
  obtain ⟨g,hg,hw,hd⟩ := hp
  refine ⟨g,hg,fun j w => ?_,hd⟩
  rw [mix_wave _ _ _ _ (hs j) (hs j),hw]
  split
  · exact clip_eq zero_le_one le_rfl
  · exact clip_eq le_rfl zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
