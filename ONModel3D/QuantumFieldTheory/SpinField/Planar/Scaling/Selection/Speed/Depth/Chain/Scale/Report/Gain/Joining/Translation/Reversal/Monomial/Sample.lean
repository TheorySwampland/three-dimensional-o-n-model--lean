module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Central

/-! Compare the actual pair of finite prices before resampling on their shared central region. The estimate is uniform on the whole small complex disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Acceleration.Order (cone)
open scoped Classical Topology
variable {m N l D₀ : ℕ} {C r : ℝ}
    {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A} {v : A → ℂ → ℂ}

theorem original_error (hD : 0 < D₀) (hc : 0 ≤ C)
    (hT : ∀ᶠ N : ℕ in atTop, ∀ x ∈ cone m (D₀*N) 0 0, ∀ w, ∀ z ∈ ball (0:ℂ) r,
      ‖(T N).u x w z - v w z‖ ≤ C / 2^(D₀*N/4)) :
    ∀ᶠ N : ℕ in atTop, ∀ l ≥ N, ∀ x : Site, x ∈ cone m N 0 0 →
      ∀ w, ∀ z ∈ ball (0:ℂ) r,
        ‖(T N).u x w z - (T l).u x w z‖ ≤
          2*C * Real.exp (-(Real.log 2/8)*N) := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp hT
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop 8] with N hN h₈ l hl x hx w z hz
  have he (j : ℕ) (hj : N ≤ j) :
      ‖(T j).u x w z - v w z‖ ≤
        C * Real.exp (-(Real.log 2/8)*N) := by
    have h := hj.trans (Nat.le_mul_of_pos_left j hD)
    exact (hi j (hN.trans hj) x (cone_scale h hx) w _ hz).trans (early_bound hc h₈ h)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (v w z) _).trans ?_
  rw [norm_sub_rev (v w _),mul_assoc 2 C,two_mul]
  exact add_le_add (he N le_rfl) (he l hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
