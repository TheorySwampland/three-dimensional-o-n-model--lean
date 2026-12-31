module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Precision
import Mathlib.Tactic.Positivity

/-! Compare spatially varying finite menus with the homogeneous
limit at all sites in the dyadic window. The local relations may
depend on the depth and Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Reference Reflect.Readout Metric Translation

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    {curve : ℂ → Data E U} {start : ℂ → U → E} {advance : ℂ → ℕ → E → E}
    {C b D γ r s L : ℝ} {M : ℕ} {mask : ℕ → Bool}
    {X : ℂ → State E U}

variable {A : Type} [MeasurableSpace A] {K : ℝ}
    {f : Family M C b D γ L s r curve start advance}

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [CompleteSpace U] [CompleteSpace V]
    {d : ℕ → ℂ → Data F V} {i : ℕ → ℂ → V → F} {a : ℕ → ℂ → ℕ → F → F}
    {g : ∀ m, Family M C b D γ L s r (d m) (i m) (a m)}

theorem spatial (W : ∀ m, Observation (g m) A K) (ℓ : A → U →L[ℂ] ℂ)
    (hK : 0 ≤ K) (hℓ : ∀ u, ‖ℓ u‖ ≤ K)
    (hl : ∀ k : ℕ, ∀ᶠ m : ℕ in atTop, ∃ l : Region ℂ F V E U,
      Locality l (3*(m/4)) (m/4) ((g m).process (stop m)) (f.process full) ∧
        ∀ n, 8*n ≤ m → ∀ x ∈ Translation.window n, ∀ u, ∀ v w, (v,w) ∈ l.low 0 0 →
          jet ((W m).read x u ∘ v) k = jet (ℓ u ∘ w) k) :
    let T := fun m => (W m).trial (stop m)
    let v := fun u => f.tilt (ℓ u) full
    (∃ δ R, ∀ m, (T m).Disk δ R) ∧
      (∀ u, DifferentiableOn ℂ (v u) (ball 0 s)) ∧
      ∀ k, ∃ C' > (0:ℝ), ∃ c > (0:ℝ),
        ∀ᶠ m : ℕ in atTop, ∀ n, 8*n ≤ m → ∀ x ∈ Translation.window n, ∀ u,
          |jet ((T m).u x u) k - jet (v u) k| ≤ C' * Real.exp (-c*m) := by
  have hs := f.patch.positive
  have hp := price_pos C f.patch.cost
  obtain ⟨δ,hδ,hδ',he⟩ := small_disk (K*price C L) hs
  refine ⟨⟨δ,_,fun m => (W m).disk hK hδ hδ' he _⟩,fun _ => f.tilt_smooth _ _,
    Approximation.precision hs (mul_nonneg hK hp.le) ?_⟩
  intro k
  filter_upwards [hl k] with m hm n hn x hx u
  obtain ⟨l,hh,hv⟩ := hm
  exact ⟨_,_,(g m).approximate ((W m).read x u) (stop m) le_rfl
      (mul_le_mul_of_nonneg_right ((W m).bound x u) hp.le),
    f.approximate (ℓ u) full le_rfl (mul_le_mul_of_nonneg_right (hℓ u) hp.le),
    local_jet (f := g m) (g := f) hh (hv n hn x hx u)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
