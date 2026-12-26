module

public import ONModel3D.StatisticalMechanics.Cylinder.Gauge.Tilt

/-! Return finite-mode limits from the selected field to the physical zero-field prism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge

open Filter MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace Topology

variable {N L : ℕ+}

open Affinity (half)
open Cylinder.Periodic (T)
variable {C β : ℝ} {r R M : ℕ} [NeZero M]

open Shape (widths)
open scoped BoundedContinuousFunction
variable {ρ m A : ℝ} {t : ℕ+ → ℝ}

theorem remove (hN : 2 ≤ N.val) (hβ : 0 ≤ β)
    (hρ : 0 < ρ) (hm : 0 < m) (ht : ∀ᶠ L in widths, 0 < t L)
    (hs : Shape.SmallEndpoint N β ρ m M t) (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M)
    (hc : 0 ≤ C) {F : (L : ℕ+) → Layer N L × Layer N L → ℝ}
    (hf : ∀ L, Measurable (F L)) (hb : ∀ L z, ‖F L z‖ ≤ C) :
    Tendsto (fun L : ℕ+ => (∫ σ, test (F L) (Periodic.read (half L r) σ)
        ∂Bias.tilt N L β M (Shape.field L ρ m (t L))) -
      ∫ p, F L (Mixture.sample r p) ∂Mixture.prism N L β (M*L.val)) widths (𝓝 0) := by
  have hd := Bias.remove hρ hm ht hs hc
    (fun L => invariant (F L) (M*L.val) (half L r))
    (fun L => (measurable_average (hf L)).comp
      (Periodic.continuous_read N L (M*L.val) (half L r)).measurable)
    (fun L _ => norm_average hc (hb L) _)
  refine hd.congr' ?_
  filter_upwards [Shape.even] with L hL
  rw [integral_tilt hc (hf L) (hb L),
    integral_zero_field hN hβ hL hr hR hM rfl (hf L) (hb L)]

def Tilted (N : ℕ+) (β ρ m A : ℝ) (r R M : ℕ) [NeZero M] (t : ℕ+ → ℝ) : Prop :=
  ∀ (S : Finset Mehler.Label) (f : Reading.Full N S →ᵇ ℝ),
    Tendsto (fun L : ℕ+ => ∫ σ, test (fun z => f (Reading.Z S A z))
      (Periodic.read (half L r) σ) ∂Bias.tilt N L β M (Shape.field L ρ m (t L))) widths
      (𝓝 (∫ z, f (Observe.embed z) ∂Mixture.model N S ρ r R))

theorem Tilted.finiteLaw (h : Tilted N β ρ m A r R M t) (hN : 2 ≤ N.val) (hβ : 0 ≤ β)
    (hρ : 0 < ρ) (hm : 0 < m) (ht : ∀ᶠ L in widths, 0 < t L)
    (hs : Shape.SmallEndpoint N β ρ m M t) (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) :
    Mixture.FiniteLaw N β ρ A r R M := by
  intro S f
  have := Reading.borel_full N S
  have hd := remove hN hβ hρ hm ht hs hr hR hM (norm_nonneg f)
    (F := fun _ z => f (Reading.Z S A z))
    (fun L => f.continuous.measurable.comp (Reading.measurable_Z N L S A))
    (fun _ _ => f.norm_coe_le_norm _)
  have he := (h S f).sub hd
  rw [sub_zero] at he
  exact he.congr (fun _ => sub_sub_cancel _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge
end
