module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Uniform
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

/-! The support cutoff and the contact core are chosen at reciprocal
radii. Only two finite lattice tables are used to obtain the speed
estimate for the original, possibly noncompact, reference probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Speed (spacing error exponential)
open Contact (width width_bounds PairWard)
open Discrete (Raw Partition price signal changeError testError loss_le testError_le loss)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {U : ℝ → Raw} {t₀ α d ε A B β ξ γ κ τ η L C K μ R σ : ℝ}

variable {H : ℝ → ℝ} {δ r q : ℝ}

theorem bound_of_ward (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test) (hH : ∀ᶠ t in atTop, 0 ≤ H t)
    (hβ : β < ξ) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : ∀ᶠ t in atTop, Charge.Regular (boxSum ν) δ B (meshRadius (spacing t)))
    (hr' : 0 < r) (h₀ : 0 ≤ q) (h₁ : q < 1) (hC : 0 ≤ C)
    (h : ∀ᶠ t in atTop, ∃ T : Insertion (spacing t),
      T.Ward ν i.l i.f q (C * (H t + error ξ t ^ r)) (C * error ξ t ^ r) ∧
      PairWard T ν (probe ξ τ t p) (width ξ τ t) q (C * (H t + error ξ t ^ r)) (C * error ξ t ^ r)) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  obtain ⟨P, hP, hp'⟩ := mass_bound hν i.f
  obtain ⟨Q, hQ, hq'⟩ := mass_bound hν (fun _ : Fin 2 => p)
  obtain ⟨L, K, D, hL, hK, -, hc⟩ := comparison hν hS hp i hξ hξ₁ hτ hδ hB hr
  have hq := sub_pos.mpr h₁
  let J := (C + i.n * 27 * (1 - q)⁻¹ * C * P) + K * (C + 2 * 27 * (1 - q)⁻¹ * C * Q)
  have hJ : 0 ≤ J := by unfold J; positivity
  refine (bound_iff hν hS hp i hH hβ hξ hξ₁ hτ hδ hB hr).mpr ⟨J, hJ, ?_⟩
  filter_upwards [hc, h, hH, width_bounds hξ hξ₁ hτ, Speed.error_rpow_le hβ hr']
    with t hcoeff ht ht' hw hε
  obtain ⟨T, hf, hg⟩ := ht
  have he := Real.rpow_pos_of_pos (Speed.error_pos ξ t) r
  have hD : 0 ≤ C * (H t + error ξ t ^ r) := by positivity
  have hF := T.ward_bound hν h₀ h₁ hD (hp' _) hf
  have hY := hg.bound hν hw.1 h₀ h₁ hD (fun l =>
    (mass_le p ν _ (scale ξ τ t) l).trans (hq' _ _))
  refine (Estimate.cancel (hL.trans_le hcoeff.1) hcoeff.2.1 hF hY).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε) hJ)
  have hE := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ht' : error ξ t ^ r ≤ H t + error ξ t ^ r) hC
  exact (add_le_add (add_le_add hE le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add hE le_rfl) hK)).trans_eq (by unfold J; ring)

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
      Table P ν (U t) i.l (points ν (spacing t) i) (weight ν (spacing t) i.f)
        (price (U t)) t₀ t κ τ L C (testError α d A B ξ γ t) ∧
      Table P ν (U t) (fun _ => 0)
        (nodes ν (spacing t) (scale ξ σ t) p (width ξ σ t))
        (pairWeight ν (spacing t) (scale ξ σ t) p (width ξ σ t)) (price (U t))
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
  have hf' := (hf.controls.wall hν hC ht' hm.measurable hv hc).local hν hm
  have hg' := (hg.probe hw.1).wall hν hC ht' hm.measurable hv hc
  exact ⟨P.insertion (U t), hf'.ward hν hη hL hC hE (fun s _ => hneg s) hK,
    hg'.ward hν hw.1 hm hη hL hC hE (fun s _ => hneg s) hK⟩

theorem bounds_of_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hη : 0 ≤ η) (hα : 0 < α) (hd : 0 < d)
    (hξ : 0 < ξ) (hδ : ξ < 1 / 200 * (α / 20) * d) (hδ₁ : 1 / 200 * (α / 20) * d < 1)
    (hβξ : β < ξ) (hK : ∀ t ≥ t₀, signal U t ≤ K)
    (hv : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => U s σ i j))
    (hU : ∀ᶠ t in atTop, ∃ r D, Construction.Mesh.Local ν (U t) r D)
    (h : ∀ i : Separate.Test, 0 < i.n → (∀ k, Even (Finset.univ.filter fun j => i.l j = k).card) →
      ∃ σ κ τ L C ε A B γ : ℝ, 0 < σ ∧ η < κ ∧ 0 < τ ∧ 0 ≤ L ∧ 0 ≤ C ∧
        0 < ε ∧ 0 < A ∧ 0 ≤ B ∧ 0 < γ ∧
        ∀ᶠ t in atTop, ∃ P : Discrete.Partition (spacing t),
          (∀ k ∈ P.levels, ∀ s ≥ t₀, |s - t| ≤ k * τ + L →
            price (U t - U s) s ≤ changeError α d ε B ξ t) ∧
          Table P ν (U t) i.l (points ν (spacing t) i) (weight ν (spacing t) i.f)
            (price (U t)) t₀ t κ τ L C (testError α d A B ξ γ t) ∧
          Table P ν (U t) (fun _ => 0)
            (nodes ν (spacing t) (scale ξ σ t) p (width ξ σ t))
            (pairWeight ν (spacing t) (scale ξ σ t) p (width ξ σ t)) (price (U t))
            t₀ t κ τ L C (testError α d A B ξ γ t)) :
    ∀ i : Separate.Test, Speed.Bound (exponential (signal U) t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  refine (all_bounds_iff hν hS _ _ _).mpr ?_
  intro i hn he
  obtain ⟨σ, κ, τ, L, C, ε, A, B, γ, hσ, hκ, hτ, hL, hC, hε, hA, hB, hγ, ht⟩ := h i hn he
  exact bound_of_mesh hν hS hp i hμ hR hcharge hσ hη hκ hτ hL hC hα hd hε hA hB
    hγ hξ hδ hδ₁ hβξ hK hv hU ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
