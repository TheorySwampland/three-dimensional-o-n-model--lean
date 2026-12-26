module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Ordinary
public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Power

/-! At every positive half-time, the product of two columns with one
endpoint transformed gives the trace of the symmetry on the energy levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

theorem twist_eq (β b : ℝ) (m : ℕ) (u : Layer N L ≃ₜ Layer N L) :
    twist β b m u =
      (∫ s, ⟪strip N L β (m-1) (u s),strip N L β (m-1) s⟫_ℂ ∂law N L) /
        (b : ℂ)^(2*m) := by
  have hc : Continuous (fun p : Layer N L × Layer N L =>
      power N L β m (p.1,p.2) * power N L β m (p.1,u p.2)) :=
    (power N L β m).continuous.mul ((power N L β m).continuous.comp
      (continuous_fst.prodMk (u.continuous.comp continuous_snd)))
  simp_rw [twist,product]
  rw [integral_integral_swap (f := fun s v => power N L β m (s,v) * power N L β m (s,u v))
    (Large.Charge.integrable_of_continuous _ hc)]

theorem twisted (hβ : 0 ≤ β) (h : IsVacuumValue N L β b) {m : ℕ} (hm : 0 < m)
    (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) :
    HasSum (fun E : ℝ => (Real.exp (-((2*m:ℕ) : ℝ)*E) : ℂ) *
      LinearMap.trace ℂ _ (block u hu hk b E)) (twist β b m u) := by
  have hs := weighted hβ h.1 (m-1) (m-1) u hu hk
  rw [show m-1+(m-1)+2 = 2*m by omega] at hs
  rw [twist_eq]
  exact hs

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
