module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Coefficient
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

/-! The two magnetic legs of the normalizing pair have a moving
relative separation. Their local predictions may lose one inverse
separation and a fixed polynomial in both physical centers. The
proof uses only their absolute sampling sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Speed (spacing exponential error)
open Discrete (Raw Partition price signal changeError testError loss_le testError_le loss)
open Contact (width width_bounds)
open Tail (points nodes pairWeight scale)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {U : ℝ → Raw} {t₀ α d ε A B β ξ γ κ τ η L C K μ R σ : ℝ}

abbrev Weight (n : ℕ) := Spacing → (Fin n → Fin 2) → (Fin n → Site) → ℝ

def Summed {n : ℕ} (X : Finset (Fin n → Site)) (w : (Fin n → Site) → ℝ)
    (G : (Fin n → Site) → ℝ) (D : ℝ) : Prop :=
  (∀ x ∈ X, 0 ≤ G x) ∧ ∑ x ∈ X, |w x| * G x ≤ D

def Joint (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : ℝ → Raw) (p : RealTest)
    (i : Separate.Test) (f : Weight i.n) (g : Weight 2) (t₀ α d ε A B ξ γ κ τ L C σ t : ℝ) : Prop :=
  let a := spacing t
  let s := scale ξ σ t
  let m := width ξ σ t
  ∃ (P : Partition a) (u : Fin i.n → Fin 2) (v : Fin 2 → Fin 2),
    (∀ j ∈ P.levels, ∀ r ≥ t₀, |r - t| ≤ j * τ + L →
      price (U t - U r) r ≤ changeError α d ε B ξ t) ∧
    Test P ν (U t) i.l (points ν a i) (weight ν a i.f) (f a u)
      (price (U t)) t₀ t κ τ L C (testError α d A B ξ γ t) ∧
    Test P ν (U t) (fun _ => 0) (nodes ν a s p m) (pairWeight ν a s p m)
      (g a v)
      (price (U t)) t₀ t κ τ L C (testError α d A B ξ γ t)

theorem bound_of_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) {f : Weight i.n} {g : Weight 2}
    (hf' : ∃ F : ℝ, 0 ≤ F ∧ ∀ a l, Summed (points ν a i) (weight ν a i.f) (f a l) F)
    (hg' : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ a s m, 0 < m → ∀ v,
      Summed (nodes ν a s p m) (pairWeight ν a s p m) (g a v) Y)
    (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hσ : 0 < σ) (hη : 0 ≤ η) (hκ : η < κ) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hα : 0 < α) (hd : 0 < d) (hε : 0 < ε) (hA : 0 < A) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hξ : 0 < ξ) (hδ : ξ < 1 / 200 * (α / 20) * d) (hδ₁ : 1 / 200 * (α / 20) * d < 1)
    (hβξ : β < ξ) (hK : ∀ t ≥ t₀, signal U t ≤ K)
    (hv : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => U s σ i j))
    (hU : ∀ᶠ t in atTop, ∃ r D, Construction.Mesh.Local ν (U t) r D)
    (h : ∀ᶠ t in atTop, Joint ν U p i f g t₀ α d ε A B ξ γ κ τ L C σ t) :
    Speed.Bound (exponential (signal U) t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  obtain ⟨u, V, _, hu, _, hV, _, hreg, _⟩ :=
    Record.Axis.both_of_charge_history hν hμ hR hcharge
  have hneg := fun t => Discrete.signal_nonneg U t
  have hb := Speed.exponential_nonneg hη (fun s _ => hneg s) hK
  have hξ₁ := hδ.trans hδ₁
  obtain ⟨F, hF, hf⟩ := hf'
  obtain ⟨Y, hY, hy⟩ := hg'
  obtain ⟨M, hM, hm⟩ := coefficient hν hS hp i hξ hξ₁ hσ (by positivity : 0 < 3 / 2 + u) hV.le hreg
  let q := ratio κ η τ
  have hq : 0 < 1 - q := sub_pos.mpr (ratio_lt hκ hτ)
  let D := 27 * (1 - q)⁻¹ * (C * Real.exp (η * L))
  have hD : 0 ≤ D := by unfold D; positivity
  let J := (C + i.n * D * F) + M * (C + 2 * D * Y)
  have hJ : 0 ≤ J := by unfold J; positivity
  refine (Tail.reading_speed hν hS hp i hμ hR hcharge hξ hξ₁ hσ
    (Eventually.of_forall hb) hβξ).mpr ⟨J, hJ, ?_⟩
  filter_upwards [h, hU, loss_le hα hd hε hA hB hξ hδ hδ₁ hγ, width_bounds hξ hξ₁ hσ,
    hm, Speed.error_rpow_le hβξ (half_pos hγ)] with t ht hl he hw hm' hε'
  obtain ⟨P, l, v, hchange, h₁, h₂⟩ := ht
  obtain ⟨r, Z, hz⟩ := hl
  have ht' := (testError_le α d A B ξ γ t ε).trans he
  have hc (j) (hj : j ∈ P.levels) (s) (hs : t₀ ≤ s) (hdist : |s - t| ≤ j * τ + L) :
      price (U t - U s) s + testError α d A B ξ γ t ≤ error ξ t ^ (γ / 2) := by
    refine (add_le_add (hchange j hj s hs hdist) le_rfl).trans (le_trans (le_of_eq ?_) he)
    simp only [loss, changeError, testError, add_assoc]
  have hE := (Real.rpow_pos_of_pos (Speed.error_pos ξ t) (γ / 2)).le
  obtain ⟨h₃, hF'⟩ := hf (spacing t) l
  obtain ⟨h₄, hY'⟩ := hy (spacing t) (scale ξ σ t) _ hw.1 v
  have hX := (h₁.wall hC h₃ ht' hz.measurable hv hc).estimate hν hz hη hκ hτ hC hE
    (fun s _ => hneg s) hK h₃ hF'
  have hZ := (h₂.wall hC h₄ ht' hz.measurable hv hc).estimate hν hz hη hκ hτ hC hE
    (fun s _ => hneg s) hK h₄ hY'
  rw [Nat.cast_ofNat] at hZ
  refine (Estimate.cancel hm'.1 hm'.2 hX hZ).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε') hJ)
  have hg := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hb t) :
    error ξ t ^ (γ / 2) ≤ exponential (signal U) t₀ η t + error ξ t ^ (γ / 2)) hC
  exact (add_le_add (add_le_add hg le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add hg le_rfl) hM)).trans_eq (by unfold J D q; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
end
