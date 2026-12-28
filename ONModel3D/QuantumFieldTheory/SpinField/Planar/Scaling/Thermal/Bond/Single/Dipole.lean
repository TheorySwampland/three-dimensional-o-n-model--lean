module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Prediction

/-! The two comparisons for the true annular dipole are
performed before truncation. The window and the residual use
the same radius and the same underlying field realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {X : ℕ → Pulse} {hQ : HasProducts Q} {T : Template} {n : ℕ → ℕ}

def Shrinks (X : ℕ → Pulse) : Prop :=
  ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ∃ b : ℝ, 0 < b ∧ b < δ ∧ (X m).supported b

def Estimate (X : ℕ → Pulse) (hQ : HasProducts Q) : Prop :=
  ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ∃ r : ℝ, 1/8 < r ∧ r < 1/4 ∧
    Tested ((X m).value hQ) r (1+δ)

def Residual (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (X : ℕ → Pulse) : Prop :=
  ∀ (u : ℕ → ℕ) (hu : ∀ i, 0 < u i), Tendsto u atTop atTop →
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q →
    ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ∀ᶠ i in atTop, ∃ c : ℝ,
      ‖predicted ν (width 1 (u i)) ((X m).actual ν hS f (reciprocal (u i) (hu i))) -
        c • P ν (width 1 (u i)) 0‖ ≤ δ

theorem Barrier.integer (hb : Barrier ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hx : Shrinks X) (he : Estimate X hQ) (hr : Residual ν hS f Q X)
    (ht : ∀ m, T.inner m = (X m).trim (n m))
    (hc : ∀ m, (X m).Close hQ (n m) (1/(m+1:ℝ))) (Δ : ℝ) :
    Integer (T.annulus Δ) ν hS f Q := by
  intro u hu htu hl ε hε
  have hp : 1 < Real.sqrt (1+ε) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one
      (show (1:ℝ) < 1+ε by linarith only [hε])
  let δ := min (ε/2) ((Real.sqrt (1+ε) - 1)/3)
  have hδ : 0 < δ := lt_min (half_pos hε) (by linarith only [hp])
  filter_upwards [hx (1/8) (by norm_num),he δ hδ,hr u hu htu hl δ hδ,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hδ] with m hm hf hg hd
  obtain ⟨b,hb₀,hb₁,hX⟩ := hm
  obtain ⟨r,hr₀,hr₁,hY⟩ := hf
  rw [T.unit_inner,ht m]
  filter_upwards [hb.predict hν htu hl _ hX hb₀ hb₁ hr₀ hr₁ (by positivity) hY hδ,
    hg,(hc m).2 ν hS f u hu hl] with i hi hi' hi''
  let R := width 1 (u i)
  let A := (X m).actual ν hS f (reciprocal (u i) (hu i))
  let F := sample ν hS f (reciprocal (u i) (hu i)) ((X m).trim (n m))
  have hclose : ‖predicted ν R F - predicted ν R A‖ ≤ δ := by
    rw [norm_sub_rev]
    exact (predict_contraction hν R A F).trans (hi''.le.trans hd)
  apply (gram_distance hν).mpr
  constructor
  · apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_le_norm_sub_add _ (predicted ν R A)).trans ((add_le_add hclose hi).trans
      (by linarith only [show δ ≤ (Real.sqrt (1+ε)-1)/3 from min_le_right _ _]))
  obtain ⟨c,hc'⟩ := hi'
  refine ⟨c,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  rw [← dist_eq_norm] at hc' hclose ⊢
  exact (dist_triangle _ _ _).trans ((add_le_add hclose hc').trans
    (by linarith only [show δ ≤ ε/2 from min_le_left _ _]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
