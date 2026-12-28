module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Source

/-! Local predictions for the truncated reference pair. Neither the
partition nor the single-leg expansion is required at separations
within the contact core. The tensor is chosen before the truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian Filter MeasureTheory Stress.Fixed
open Discrete (Partition Raw Window moment observable signal price vector tensor radial edge diff)
open Speed (spacing error exponential)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : Spacing} {U : Raw}
    {b : ℝ → ℝ} {t₀ t κ τ L C E F η K : ℝ} {m r : ℕ} {p : RealTest} {P : Partition a}

def gradient (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (U : Raw)
    (W : Window 2) (x : Fin 2 → Site) : ℝ :=
  a.val ^ 3 * ∑' y, W.χ x y * ∑ j, ∑ i, diff a i (W.v x j) y *
    moment ν (fun _ => 0) x (tensor a U i j) y

def Probe (P : Partition a) (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Raw)
    (p : RealTest) (m : ℕ) (b : ℝ → ℝ) (t₀ t κ τ L C E : ℝ) : Prop :=
  ∃ (W : Window 2) (l : Fin 2 → Fin 2),
    (∀ x, weight ν a (fun _ => p) x ≠ 0 → (m : ℝ) < dist (x 1) (x 0) → P.Covers W x) ∧
    |away ν a p m (velocity ν (fun _ => 0)) - away ν a p m (gradient ν a U W)| ≤ C * E ∧
    ∀ x, weight ν a (fun _ => p) x ≠ 0 → (m : ℝ) < dist (x 1) (x 0) →
      ∀ j k, k ∈ P.levels → ∀ z ∈ (P.shell k).offsets,
      ∃ s ≥ t₀, |s - t| ≤ k * τ + L ∧
        |(P.shell k).r ^ 3 * (P.shell k).length * (W.mask x j k z *
            moment ν (fun _ => 0) x (observable a U (P.channel k)) (P.anchor k (x j) + z)) -
          (P.shell k).b z * spinMoment ν (fun _ => 0) x| ≤
          C * spinMoment ν l x * ((b s + E) * Real.exp (-κ * (k * τ)))

theorem Probe.ward (h : Probe P ν U p m b t₀ t κ τ L C E)
    (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m) (hU : Construction.Mesh.Local ν U r K)
    (hη : 0 ≤ η) (hL : 0 ≤ L) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hb : ∀ s ≥ t₀, 0 ≤ b s) {B : ℝ} (hB : ∀ s ≥ t₀, b s ≤ B) :
    PairWard (P.insertion U) ν p m (ratio κ η τ)
      (C * Real.exp (η * L) * (exponential b t₀ η t + E)) (C * Real.exp (η * L) * E) := by
  obtain ⟨W, l, hc, he, hs⟩ := h
  let T := P.insertion U
  have hw : away ν a p m (fun x => T.total (T.reading ν (fun _ => 0) W.mask x)) =
      away ν a p m (gradient ν a U W) := by
    apply tsum_congr
    intro x
    by_cases hr : retained m x = 0
    · simp [hr]
    by_cases hz : weight ν a (fun _ => p) x = 0
    · simp [hz]
    apply congrArg (retained m x * ·)
    apply congrArg (weight ν a (fun _ => p) x * ·)
    rw [gradient, Discrete.cutoff a (W.χ x) (W.v x) (fun _ => 0) x hν hU (W.finite x)]
    exact P.expand W x (hc x hz (separated hm hr))
      (fun c => moment ν (fun _ => 0) x (observable a U c))
  rw [← hw] at he
  refine ⟨l, W.mask, he.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hC (Real.one_le_exp_iff.mpr (mul_nonneg hη hL))) hE), ?_⟩
  intro x hx hr j k hk z hz
  obtain ⟨s, hs₀, hd, hlocal⟩ := hs x hx hr j k hk z hz
  exact hlocal.trans ((mul_le_mul_of_nonneg_left (local_signal hη hb hB hE κ hs₀ hd)
    (mul_nonneg hC ((Mesh.input_of_free hν).positive 2 l x))).trans_eq (by ring))

theorem Probe.wall {V : ℝ → Raw} (h : Probe P ν (V t) p m (price (V t)) t₀ t κ τ L C E)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 ≤ C) (hE : E ≤ F)
    (hu : ∀ i j, Measurable (fun σ => V t σ i j))
    (hv : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V s σ i j))
    (hd : ∀ k ∈ P.levels, ∀ s ≥ t₀, |s - t| ≤ k * τ + L → price (V t - V s) s + E ≤ F) :
    Probe P ν (V t) p m (signal V) t₀ t κ τ L C F := by
  obtain ⟨W, l, hcov, hw, hl⟩ := h
  refine ⟨W, l, hcov, hw.trans (mul_le_mul_of_nonneg_left hE hC), ?_⟩
  intro x hx hr j k hk z hz
  obtain ⟨s, hs, hg, hb⟩ := hl x hx hr j k hk z hz
  have hcost : price (V t) s + E ≤ signal V s + F := by
    refine (add_le_add (Discrete.price_le hu (hv s hs) s) le_rfl).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (hd k hk s hs hg)
  exact ⟨s, hs, hg, hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcost (Real.exp_pos _).le)
      (mul_nonneg hC ((Mesh.input_of_free hν).positive 2 l x)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
end
