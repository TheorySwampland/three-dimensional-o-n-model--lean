module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Window

/-! Near-point normalization and removal of the preparation width.
The lattice limit is taken with the width fixed. Constants are uniform
in that width and in the later position of the distant point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (prediction IsBoundedObservable)
open Stress.Fixed.Shell (mirror mirror_nonneg Transfers)
open NonGaussian (betaChi)
open Wall (Observable)
open Mixing (factor distance factor_pos cast_distance distance_le)
open scoped Topology

open Stress.Fixed (prediction_smul)
open Delete.Exterior (limits Near)

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {X : κ → ι → Observable} {a : κ → ℝ} {C d : ℝ}
  {P : ℝ × κ × ι → Wall.Pair}

def Represents (l : Filter ι) (m : Filter κ) (a : κ → ℝ) (d : ℝ)
    (X : κ → ι → Observable) (P : ℝ × κ × ι → Wall.Pair) : Prop :=
  ∀ᶠ z in limits l m, ∀ σ, (P z).X σ = (a z.2.1)^(-d) * X z.2.1 z.2.2 σ

theorem near (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hC : 0 < C)
    (hn : Tendsto N l atTop) (ha : Tendsto a m (𝓝 0))
    (h : ∀ᶠ j in m, 0 < a j ∧ Window l N (X j) (a j) d C)
    (hr : Represents l m a d X P) :
    Near (limits l m) (fun z => N z.2.2) P d := by
  obtain ⟨E,hE,hfull⟩ := full (l := l) (N := N) ht hd hC
  refine ⟨E,hE,?_⟩
  intro s hs
  have h₁ : ∀ᶠ z in limits l m, 0 < a z.2.1 ∧
      DependsOn (X z.2.1 z.2.2) (box ⌊s * N z.2.2⌋₊ : Set Site) ∧
      prediction (X z.2.1 z.2.2) ⌊s * N z.2.2⌋₊ ≤ E * (a z.2.1 / s)^d := by
    refine eventually_curry_iff.mpr (.of_forall fun _ => eventually_curry_iff.mpr ?_)
    filter_upwards [h,ha.eventually_le_const (by positivity : 0 < s / 16)] with j hj hs'
    exact (hfull hj.1 (by linarith only [hs']) hn hj.2).mono fun i hi => ⟨hj.1, hi⟩
  filter_upwards [h₁,hr] with z hz he
  obtain ⟨ha',hd',hp⟩ := hz
  refine ⟨fun σ τ hστ => ?_,?_⟩
  · rw [he,he,hd' hστ]
  · have he' : ⇑(P z).X = (a z.2.1)^(-d) • ⇑(X z.2.1 z.2.2) := funext he
    rw [he',prediction_smul, abs_of_pos (Real.rpow_pos_of_pos ha' _)]
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
    rw [Real.rpow_neg ha'.le, Real.div_rpow ha'.le hs.le]
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
