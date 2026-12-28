module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interval

/-! The dyadic charge-two history already used for the magnetic
dimension suffices to remove the full contact core of the reference
probe. All local comparisons below involve separated sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Speed (spacing error exponential)
open Discrete (Raw Partition price signal changeError testError loss_le testError_le loss)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {U : ℝ → Raw} {t₀ α d ε A B β ξ γ κ τ η L C K μ R σ : ℝ}

/-- The reference pair may be an arbitrary nonzero Schwartz probe.
The original Ward insertion is only tested outside the relative core
of radius floor(meshRadius times the chosen smoothing power). -/
theorem bound_of_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hσ : 0 < σ) (hη : 0 ≤ η) (hκ : η < κ) (hτ : 0 < τ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hα : 0 < α) (hd : 0 < d) (hε : 0 < ε) (hA : 0 < A) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hξ : 0 < ξ) (hδ : ξ < 1 / 200 * (α / 20) * d) (hδ₁ : 1 / 200 * (α / 20) * d < 1)
    (hβξ : β < ξ) (hK : ∀ t ≥ t₀, signal U t ≤ K)
    (hv : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => U s σ i j))
    (hU : ∀ᶠ t in atTop, ∃ r D, Construction.Mesh.Local ν (U t) r D)
    (h : ∀ᶠ t in atTop, ∃ P : Partition (spacing t),
      (∀ k ∈ P.levels, ∀ s ≥ t₀, |s - t| ≤ k * τ + L →
        price (U t - U s) s ≤ changeError α d ε B ξ t) ∧
      P.Controls ν (U t) i.l i.f (price (U t)) t₀ t κ τ L C (testError α d A B ξ γ t) ∧
      Probe P ν (U t) p (width ξ σ t) (price (U t))
        t₀ t κ τ L C (testError α d A B ξ γ t)) :
    Speed.Bound (exponential (signal U) t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  obtain ⟨u, V, Z, hu, -, hV, -, hreg, -⟩ :=
    Record.Axis.both_of_charge_history hν hμ hR hcharge
  have hneg := fun t => Discrete.signal_nonneg U t
  have hb := Speed.exponential_nonneg hη (fun s _ => hneg s) hK
  have hξ₁ := hδ.trans hδ₁
  refine bound_of_ward hν hS hp i (Eventually.of_forall hb) hβξ hξ hξ₁ hσ
    (by positivity : 0 < 3 / 2 + u) hV.le (Eventually.of_forall fun _ => hreg _)
    (half_pos hγ) (Real.exp_pos _).le (ratio_lt hκ hτ)
    (mul_nonneg hC (Real.exp_pos (η * L)).le) ?_
  filter_upwards [h, hU, loss_le hα hd hε hA hB hξ hδ hδ₁ hγ, width_bounds hξ hξ₁ hσ]
    with t ht hl he hw
  obtain ⟨P, hchange, hf, hg⟩ := ht
  obtain ⟨r, D, hm⟩ := hl
  have ht' := (testError_le α d A B ξ γ t ε).trans he
  have hc (k) (hk : k ∈ P.levels) (s) (hs : t₀ ≤ s) (hdist : |s - t| ≤ k * τ + L) :
      price (U t - U s) s + testError α d A B ξ γ t ≤ error ξ t ^ (γ / 2) := by
    refine (add_le_add (hchange k hk s hs hdist) le_rfl).trans (le_trans (le_of_eq ?_) he)
    simp only [loss, changeError, testError, add_assoc]
  have hE := (Real.rpow_pos_of_pos (Speed.error_pos ξ t) (γ / 2)).le
  have hf' := (hf.wall hν hC ht' hm.measurable hv hc).local hν hm
  have hg' := hg.wall hν hC ht' hm.measurable hv hc
  exact ⟨P.insertion (U t), hf'.ward hν hη hL hC hE (fun s _ => hneg s) hK,
    hg'.ward hν hw.1 hm hη hL hC hE (fun s _ => hneg s) hK⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
