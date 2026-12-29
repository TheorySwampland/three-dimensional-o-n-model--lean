module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Turn.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Turn.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Collar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual visit failure is small at any fixed power, while
the same withheld panel geometry is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power

open Finset StatisticalMechanics MeasureTheory NonGaussian
open Equator.Window Equator.Window.Ramp
open Budget.Plan Budget.Plan.Grid Budget.Plan.Scale
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Budget.Trial.Substitute (Comparison Perturbation remain)
open LayerBridge.Surface (InRegion)
open Stress.Fixed.Construction.Displacement.Report
open scoped Real

variable {ν μ : State} {R : ℕ} {N X B : ℝ} {t : Grid ν R N}
    {c : Site} {S V J P : Finset Site} {Y₀ Y : Panel}
    {g : Gap c R S} (q : t.Visit (t.U g J))

def tailOrder (k : ℕ) : ℕ := (k+24)*2+1

def Projection (μ : State) (k : ℕ) : Prop :=
  ∃ (ρ : State) (K : ℝ), 1 ≤ K ∧
    TrialThreshold t.α t.C (4*t.C*K) N (step t.J) ∧
    Prepared ν ρ μ q.o q.T (J ∪ q.L ∪ q.Z)
      t.α K N (step t.J) (t.height q.i) t.r (1/N^k)

private theorem eight (t : Grid ν R N) : 8 ≤ N :=
  t.large.trans (Real.rpow_le_self_of_one_le t.size.one (by linarith only [t.size.small]))

private theorem total_error (t : Grid ν R N) (k : ℕ) :
    1/N^(tailOrder k) + 1/N^(tailOrder k) ≤ 1/N^((k+24)*2) := by
  have hN := t.size.base
  rw [tailOrder, ← add_div, pow_succ]
  field_simp
  linarith only [eight t]

private theorem tail_small (t : Grid ν R N) (k : ℕ) :
    1/N^((k+24)*2) ≤ 1/N^48 :=
  one_div_le_one_div_of_le (pow_pos t.size.base _) (pow_le_pow_right₀ t.size.one (by omega))

private theorem bad_price (t : Grid ν R N) (k : ℕ) {C d β : ℝ}
    (hc : C ≤ N^10) (hd : d ≤ 5) (hβ : β ≤ 1/N^((k+24)*2)) (hB : 1 ≤ B) :
    (C + d) * Real.sqrt β ≤ (B/N^k)/N^9 := by
  have hn := t.size.base
  have h₈ := eight t
  have h₁ : C + d ≤ N^11 := by
    rw [pow_succ]
    have h₁₀ : 1 ≤ N^10 := one_le_pow₀ t.size.one
    nlinarith only [h₈,hc,hd,h₁₀]
  have h₂ : Real.sqrt β ≤ 1/N^(k+24) := by
    refine (Real.sqrt_le_sqrt hβ).trans_eq ?_
    have he : 1/N^((k+24)*2) = (1/N^(k+24))^2 := by rw [div_pow, one_pow, pow_mul]
    rw [he, Real.sqrt_sq (by positivity : 0 ≤ 1/N^(k+24))]
  refine (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [show N^11 * (1/N^(k+24)) = 1/N^(k+13) by
      rw [show k+24 = 11+(k+13) by omega, pow_add]
      field_simp,
    show (B/N^k)/N^9 = B/N^(k+9) by rw [pow_add]; field_simp]
  exact div_le_div₀ (zero_le_one.trans hB) hB (by positivity)
    (pow_le_pow_right₀ t.size.one (by omega))

theorem project (k : ℕ) {K : ℝ} (hk : 1 ≤ K)
    (hu : TrialThreshold t.α t.C (4*t.C*K) N (step t.J))
    (h : RelayReady k ν t.α t.C K (step t.J) N)
    (hw : 1/g.width ≤ N^t.β)
    (hμ : InRegion betaChi V μ) (he : FreeExterior μ V)
    (hv : J ∪ t.W g J ∪ P ⊆ V) : Projection q μ k := by
  have hi := subset_union_right.trans (subset_union_left.trans hv)
  exact ⟨_,K,hk,hu,h (t.resolution.level t.stop q.active)
    (he.mono ((q.reference_inside hw).trans hi))
    q.reference_neighbors (q.enclosed J) (hμ q.T ((q.inside_T hw).trans hi))⟩

theorem withheld (k : ℕ) (hμ : InRegion betaChi V μ) (hw : 1/g.width ≤ N^t.β)
    (hv : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J))
    (hy : Y.support ⊆ t.W g J)
    (hd : ∀ j ∈ Bridge.tags Y₀ ∪ Bridge.tags Y, j.1 ∈ V)
    (hproj : Projection q μ (tailOrder k))
    (hstab : ∃ E, Perturbation μ X V (J ∪ q.L) q.Z q.Q (remain Y₀ Y q.cut) q.A q.trial
      (N^(-(margin t.α/4096))) (1/N^(tailOrder k)) E) (hB : 1 ≤ B)
    (hcost : ∀ e : Set White.Sample,
      (∫ p in e, max (Budget.Centered.increment μ X V J P (t.W g J) (mask Y₀ (t.W g J)) p) 0
        ∂White.law μ X) ≤ N^10 * √((White.law μ X).real e)) :
    q.Withheld (t.W g J) μ X V J P Y₀ Y (B/N^k) := by
  obtain ⟨ρ,K,hk,u,a⟩ := hproj
  obtain ⟨E,d⟩ := hstab
  have he := total_error t k
  have hn := t.size.base
  have h := (q.background hμ hw hv hp hy hd).level
    (q.outerScreen hw hv hp) (q.innerScreen hw hv hp)
    (t.resolution.level t.stop q.active) q.short u hk a
    (t.inner_cube q.o q.i) (t.inset_cover q.active q.selected) rfl
    (q.domain hw hv) (q.enclosed J) d
    (q.clear_Q hw hv hp) q.bounded q.displayed
    (q.reads_old hw hv hp) q.absent (by positivity : 0 ≤ N^10)
    hcost (t.bad_probability (he.trans (tail_small t k)))
  exact q.withheld hw hv hp (h.weaken (bad_price t k le_rfl le_rfl he hB))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power
end
