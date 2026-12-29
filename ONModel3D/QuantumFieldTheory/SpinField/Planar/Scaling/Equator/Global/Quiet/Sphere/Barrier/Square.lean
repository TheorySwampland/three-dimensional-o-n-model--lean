module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Trim

/-! Both placements and their two collision cutoffs are evaluated
on the same sequence of magnetic tables. The second moment bound
is taken before selecting the low radial modes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Insertion.Radial
open scoped Topology InnerProductSpace Classical
open Stress.Fixed.Gap.Screen.Mode

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ : ℝ} {n : ℕ → ℕ}
variable {A C ε δ ρ t : ℝ} {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {m k r d : ℕ} {f g : ℕ → Site → Site} {w v : ℕ → Site → ℝ}
    {U V : Point 2 → Point 2} {α β : Point 2 → ℝ}
    {τ : ℕ → ℕ} {T : Hilbert K Δ →L[ℝ] Hilbert K Δ}

open Stress.Geometry

theorem Row.square (h : Row ν z K Δ n) (hp : Model K F φ)
    (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ j in atTop,
      ∀ P : Poly (n j), P.Bound ν d C →
        ‖table K Δ F φ z δ P‖^2 ≤ (∫ σ, |P.eval σ|^2 ∂ν.toMeasure) + ε := by
  have hc := h.conformal
  have hi : Transport.Placement K (inversion ∘ F) (inverseWeight Δ F φ) :=
    hp.1.invert (magnetic_conformal hc) (fun _ hx => (hp.2 _ hx).1)
  have ht := h.grows
  obtain ⟨a,ha,⟨A,t₁⟩,B,t₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((h.rounded_transport hi).and
      (h.rounded_transport hp.1))).exists
  obtain ⟨δ₁,hδ₁,he₁⟩ := h.trimMap_bound t₁ d hC (half_pos he)
  obtain ⟨δ₂,hδ₂,he₂⟩ := h.trimMap_bound t₂ d hC (half_pos he)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ hd
  have hcmp := h.agreement (hp.identity hc ha) hp hp
    (tracks_placed ht hi a Δ) (tracks_placed ht hp.1 a Δ) hδ hδ
  filter_upwards [he₁, he₂, h.tables hcmp d hC (half_pos he)]
    with r hr₁ hr₂ hpair P hP
  exact norm_bound (P.continuous_trimMapEval _ _ _) (P.continuous_trimMapEval _ _ _)
    (hr₁ δ hδ (hd.trans (min_le_left _ _)) P hP)
    (hr₂ δ hδ (hd.trans (min_le_right _ _)) P hP)
    (hpair P P hP hP)

theorem Row.observe_small (h : Row ν z K Δ n) (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ j : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ b →
      ∀ P : Poly (n j), P.Bound ν d C → second ν (P.eval - observe δ P) ≤ ε^2 := by
  obtain ⟨b,hb,herr⟩ := h.trimMap_error 18 d hC he
  refine ⟨b,hb,herr.mono fun r hr δ hδ hd P hp => ?_⟩
  have hh := hr δ hδ hd id 1 (Set.injOn_id _) (fun _ hx => (Finset.mem_sdiff.mp hx).1)
    (fun _ _ => by norm_num) (fun x _ y _ => le_mul_of_one_le_left dist_nonneg (by norm_num)) P hp
  rw [P.mapEval_id] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
