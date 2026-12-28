module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Level
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Two local estimates suffice for every visit. One controls the
prediction from the parent wall. The other controls the change of
the next true and magnetic kernels caused by the retained reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

namespace Visit

open Finset StatisticalMechanics MeasureTheory Scale Budget.Geometry
open NonGaussian (betaChi)
open Trial.Magnetic (Tag old labels fresh localH)
open Trial.Substitute (Comparison Generated remain Screen Frame Background Setting)
open LayerBridge.Surface (InRegion)
open Stress.Fixed.Construction.Displacement.Report
open scoped Real

variable {ν μ : State} {R : ℕ} {N X B : ℝ} {t : Grid ν R N}
    {c : Site} {S V J P : Finset Site} {Y₀ Y : Panel}
    {g : Gap c R S} (q : t.Visit (t.U g J))

def Projection (μ : State) : Prop :=
  ∃ (ρ : State) (K : ℝ), 1 ≤ K ∧
    Trial.Relay.TrialThreshold t.α t.C (4*t.C*K) N (step t.J) ∧
    Trial.Relay.Prepared ν ρ μ q.o q.T (J ∪ q.L ∪ q.Z)
      t.α K N (step t.J) (t.height q.i) t.r (1/N^49)

def Stability (μ : State) (X : ℝ) (V : Finset Site) (D : Finset White.Tag) : Prop :=
  ∃ E, Trial.Substitute.Perturbation μ X V (J ∪ q.L) q.Z q.Q D q.A q.trial
    (N^(-(margin t.α/4096))) (1/N^49) E

include t in
private theorem total_error : 1/N^49 + 1/N^49 ≤ 1/N^48 := by
  have h₂ := (show (2:ℝ) ≤ 8 by norm_num).trans (t.large.trans
    (Real.rpow_le_self_of_one_le t.size.one (by linarith only [t.size.small])))
  have hn := t.size.base
  rw [← add_div,pow_succ]
  field_simp
  linarith only [h₂]

theorem full (hμ : InRegion betaChi V μ) (hw : 1/g.width ≤ N^t.β)
    (hv : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J)) (hp' : Disjoint P J)
    (hy : Y.support ⊆ t.W g J)
    (hproj : q.Projection μ)
    (hstab : q.Stability μ X V (remain ⟨∅,fun _ => 0⟩ Y q.cut)) (hB : 1 ≤ B)
    (hcost : ∀ e : Set Channel.Field,
      (∫ σ in e, max (increment μ J P (t.W g J) σ) 0 ∂μ.toMeasure) ≤
        N^10 * √(μ.toMeasure.real e)) :
    q.Withheld (t.W g J) μ X V J P ⟨∅,fun _ => 0⟩ Y B := by
  obtain ⟨ρ,K,hk,u,a⟩ := hproj
  obtain ⟨E,d⟩ := hstab
  have he := total_error (t := t)
  have hn := t.size.base
  have h := (q.setting hμ hw hv hp hp' hy).level
    (q.outerScreen hw hv hp) (q.innerScreen hw hv hp)
    (t.resolution.level t.stop q.active) q.short u hk a
    (t.inner_cube q.o q.i) (t.inset_cover q.active q.selected) rfl
    (q.domain hw hv) (q.enclosed J) d
    (q.clear_Q hw hv hp) q.bounded q.displayed
    (q.reads_old hw hv hp) q.absent (by positivity : 0 ≤ N^10)
    hcost (t.bad_probability he)
  exact q.withheld hw hv hp (h.weaken (t.bad_price le_rfl (by norm_num) he hB))


theorem finite (hμ : InRegion betaChi V μ) (hw : 1/g.width ≤ N^t.β)
    (hv : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J))
    (hy : Y.support ⊆ t.W g J)
    (hd : ∀ j ∈ Bridge.tags Y₀ ∪ Bridge.tags Y, j.1 ∈ V)
    (hproj : q.Projection μ)
    (hstab : q.Stability μ X V (remain Y₀ Y q.cut)) (hB : 1 ≤ B)
    (hcost : ∀ e : Set White.Sample,
      (∫ p in e, max (Centered.increment μ X V J P (t.W g J) (mask Y₀ (t.W g J)) p) 0
        ∂White.law μ X) ≤ N^10 * √((White.law μ X).real e)) :
    q.Withheld (t.W g J) μ X V J P Y₀ Y B := by
  obtain ⟨ρ,K,hk,u,a⟩ := hproj
  obtain ⟨E,d⟩ := hstab
  have he := total_error (t := t)
  have hn := t.size.base
  have h := (q.background hμ hw hv hp hy hd).level
    (q.outerScreen hw hv hp) (q.innerScreen hw hv hp)
    (t.resolution.level t.stop q.active) q.short u hk a
    (t.inner_cube q.o q.i) (t.inset_cover q.active q.selected) rfl
    (q.domain hw hv) (q.enclosed J) d
    (q.clear_Q hw hv hp) q.bounded q.displayed
    (q.reads_old hw hv hp) q.absent (by positivity : 0 ≤ N^10)
    hcost (t.bad_probability he)
  exact q.withheld hw hv hp (h.weaken (t.bad_price le_rfl le_rfl he hB))

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
