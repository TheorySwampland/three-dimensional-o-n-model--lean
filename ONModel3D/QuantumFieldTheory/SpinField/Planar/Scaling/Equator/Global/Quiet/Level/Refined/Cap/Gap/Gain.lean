module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Frame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single exponent works simultaneously at all centers. The
constant in the comparison depends only on the norm of the
preparation and on the fixed margin of its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open Set Metric Filter
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {T : Set ℂ} {A : VonNeumannAlgebra H}
    {U : Motion H} {q : ℝ} {K : Submodule ℂ H}

def Preserves (A : VonNeumannAlgebra H) (K : Submodule ℂ H) : Prop :=
  ∀ Y ∈ A.commutant, ∀ x ∈ K, Y x ∈ K

structure Sector (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (U : Motion H)
    (K : Submodule ℂ H) (q : ℝ) : Prop where
  vacuum : Ω ∈ K
  fixed : U Ω = Ω
  acts : ∀ E, conjugate U (M E) = M E
  lower : 1 < q
  upper : q ≤ 2
  radii : ∀ p : ℂ, ∀ R : ℝ, 0 < R → ∃ X, ∃ d : Frame M Ω p R q X,
    ∀ Y ∈ (M (ball p R)).commutant, ‖Y Ω‖ = 1 → star Y (Y Ω) ∈ K →
      average d.base d.dual U Y ∈ initial X

theorem Sector.gain (g : Sector M Ω U K q) (m : Seamless M) (hΩ : ‖Ω‖ = 1)
    (h : Window.Room M T A) (ha : Preserves A K) : Gain M Ω U T A := by
  obtain ⟨R,hr,hR⟩ := (h.balls.and self_mem_nhdsWithin).exists
  change 0 < R at hR
  intro Y hY hx
  refine ⟨(‖Y‖+1)*(100/R)^q,q,by positivity,g.lower,g.upper,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds
    (show 0 < R/100 by positivity)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))]
    with s hs hs' p hp
  change 0 < s at hs
  have ht : 100/R*s ∈ Ioc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rw [div_mul_eq_mul_div,(div_le_iff₀ hR)]
    linarith only [hs']
  have he : 100/R*s*R = 100*s := by rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hR.ne']
  obtain ⟨X,d,hd⟩ := g.radii p R hR
  have hy := anti (hr p hp) hY
  have hk := ha _ (star_mem hY) _ (ha _ hY _ g.vacuum)
  have hi : M (ball p (100/R*s*R)) ≤ M (ball p R) := m.planar.isotone (ball_subset_ball (mul_le_of_le_one_left hR.le ht.2))
  have hv := d.even hΩ g.fixed (g.acts _) ht hi hy hx (hd Y hy hx hk)
  rwa [he,Real.mul_rpow (by positivity : 0 ≤ 100/R) hs.le,← mul_assoc] at hv

theorem Sector.prices [TopologicalSpace.SeparableSpace H] (g : Sector M Ω U K q)
    (m : Seamless M) (d : Read.Dyadic.Detects M Ω) (hΩ : ‖Ω‖ = 1)
    (hT : T.Nonempty) (h : Window.Room M T A) (ha : Preserves A K) : Window.Prices M Ω T A :=
  Gap.prices m d hΩ U g.fixed g.acts hT h (g.gain m hΩ h ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
