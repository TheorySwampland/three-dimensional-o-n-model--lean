module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound

/-! Pointwise bounds on the first prediction at each fixed physical
radius yield simultaneous bounds on all intervening mirror heights.
Only finitely many radii are needed on each compact height interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Shell (mirror mirror_nonneg mirror_bound_of_twist)
open Stress.Fixed.Construction.Displacement (inBox_bounded)
open NonGaussian.Threshold (free_at_chi)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {X : ι → Observable} {p : ℕ} {C : ℝ}

def Widths (l : Filter ι) (N : ι → ℕ) (p : ℕ) (C : ℝ) (X : ι → Observable) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ i in l,
    IsBoundedObservable (X i) ∧ DependsOn (X i) (box ⌊s*N i⌋₊ : Set Site) ∧
    s^p * prediction (X i) ⌊s*N i⌋₊ ≤ C

private theorem cover {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset ↥(Set.Ioc (0:ℝ) 1), Set.Icc δ 1 ⊆
      ⋃ s ∈ t, Set.Ioo (8*s.val) (16*s.val) := by
  apply isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo)
  intro x hx
  have hp := hδ.trans_le hx.1
  refine Set.mem_iUnion.mpr ⟨⟨x/12,by constructor <;> linarith [hx.2]⟩,?_⟩
  change 8*(x/12) < x ∧ x < 16*(x/12)
  constructor <;> linarith

theorem Widths.uniform (h : Widths l N p C X) (ht : Current.BoundedTwist)
    (hn : Tendsto N l atTop) (hc : 0 < C) :
    ∃ B > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ i in l, ∀ k : ℕ, δ*N i ≤ k → k ≤ N i →
      (k:ℝ)^p * mirror (freeState betaChi) (X i) k ≤ (N i:ℝ)^p * B := by
  obtain ⟨D,hD,hd⟩ := mirror_bound_of_twist free_at_chi ht
  refine ⟨16^p * (D*C),by positivity,fun δ hδ => ?_⟩
  obtain ⟨t,ho⟩ := cover hδ
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    (eventually_all_finite t.finite_toSet).mpr fun s _ =>
      (h s.val s.property.1 s.property.2).and
        (((tendsto_nat_floor_mul_atTop _ s.property.1).comp hn).eventually
          (eventually_gt_atTop 0))] with i hi hh k hk hk'
  have hN : 0 < (N i:ℝ) := Nat.cast_pos.mpr hi
  have hf : (k:ℝ) / N i ∈ Set.Icc δ 1 :=
    ⟨(le_div_iff₀ hN).mpr hk,(div_le_iff₀ hN).mpr (by rw [one_mul]; exact_mod_cast hk')⟩
  obtain ⟨s,hs,he⟩ := Set.mem_iUnion₂.mp (ho hf)
  obtain ⟨⟨hX,hx,hp⟩,hr⟩ := hh s hs
  have hs₀ := s.property.1
  change 0 < ⌊s.val*N i⌋₊ at hr
  have ha : 8 * ⌊s.val*N i⌋₊ < k := by
    have hu := (lt_div_iff₀ hN).mp he.1
    rw [mul_assoc] at hu
    have h₁ := Nat.floor_le (by positivity : 0 ≤ s.val*N i)
    exact_mod_cast (show 8*(⌊s.val*N i⌋₊:ℝ) < k by linarith)
  have hb := hd _ hr _ hX.1 (inBox_bounded _ hX hx).memLp hx _ ha
  have hv := (div_lt_iff₀ hN).mp he.2
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hv.le p) hb
    (mirror_nonneg ..) (by positivity)).trans ?_
  rw [mul_pow,mul_pow]
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp hD.le) (by positivity : 0 ≤ (16:ℝ)^p)) (by positivity))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
