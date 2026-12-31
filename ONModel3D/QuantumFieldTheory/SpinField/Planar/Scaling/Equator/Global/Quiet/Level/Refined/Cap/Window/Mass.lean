module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Dominate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Operator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The limiting half edge is affine on preparations on every
domain where their normalized rays have a local measurement plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric Filter
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Surface (State)
open Cap.Local (ray Four)
open Refined.Reading (Ordinary)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x y u v w Ω : H}
    {R : VonNeumannAlgebra H} {κ s a b δ i o : ℝ} {c : ℂ} {step : ℕ → ℝ} {E T : Set ℂ}

def mass (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ : ℝ)
    (step : ℕ → ℝ) (E T : Set ℂ) (x : H) :=
  ‖x‖^2 * edge M (ray Ω x) Ω κ step E T

theorem mass_unit (hx : ‖x‖ = 1) :
    mass M Ω κ step E T x = edge M x Ω κ step E T := by
  rw [mass,Local.ray_unit hx,hx,one_pow,one_mul]

theorem mass_scale (ha : 0 < a) (x : H) :
    mass M Ω κ step E T ((a:ℂ) • x) = a^2 * mass M Ω κ step E T x := by
  by_cases hx : x = 0
  · simp [hx,mass]
  have hz := smul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hx
  have he : ray Ω ((a:ℂ) • x) = ray Ω x := by
    simp only [ray,ite_eq_right hz,ite_eq_right hx,Read.Mix.direction_smul ha]
  rw [mass,mass,he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_pow,mul_assoc]

theorem tested (hΩ : ‖Ω‖ = 1) (hx : Blend.Prepared R Ω x) :
    Corner.Mix.Admissible R x Ω := by
  obtain ⟨Y,hY,rfl⟩ := hx
  exact Corner.Approx.prepared hΩ hY

local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H]

theorem mass_pair (h : State G w s) (hΩ : ‖G.vacuum‖ = 1) (hw : ‖w‖ = 1)
    (ho : Ordinary P w G.vacuum κ) (g : Pair P κ c b δ i o)
    (hs : Tendsto step atTop (𝓝[>] 0))
    (hx : Plan P (ray G.vacuum x) G.vacuum κ step (ball c b) (ring c i o))
    (hy : Plan P (ray G.vacuum y) G.vacuum κ step (ball c b) (ring c i o))
    (hu : Plan P (ray G.vacuum u) G.vacuum κ step (ball c b) (ring c i o))
    (hv : Plan P (ray G.vacuum v) G.vacuum κ step (ball c b) (ring c i o))
    (e : Four (P (ring c i o)) x y u v G.vacuum) :
    let F := mass P G.vacuum κ step (ball c b) (ring c i o)
    F x + F y = F u + F v := by
  obtain ⟨r,hr⟩ := sequence h hΩ hw ho g hs hx hy hu hv e
  have he := Transverse.Circles.ball c g.target.positive
  have h₁ := limit h he hx (v := fun n => (r n).1) (hr.mono fun _ h => h.1)
  have h₂ := limit h he hy (v := fun n => (r n).2.1) (hr.mono fun _ h => h.2.1)
  have h₃ := limit h he hu (v := fun n => (r n).2.2.1) (hr.mono fun _ h => h.2.2.1)
  have h₄ := limit h he hv (v := fun n => (r n).2.2.2) (hr.mono fun _ h => h.2.2.2.1)
  exact tendsto_nhds_unique_of_eventuallyEq ((h₁.const_mul (‖x‖^2)).add (h₂.const_mul (‖y‖^2)))
    ((h₃.const_mul (‖u‖^2)).add (h₄.const_mul (‖v‖^2))) (hr.mono fun _ h => h.2.2.2.2)

theorem affine (h : State G w s) (hΩ : ‖G.vacuum‖ = 1) (hw : ‖w‖ = 1)
    (ho : Ordinary P w G.vacuum κ) (g : Pair P κ c b δ i o)
    (hs : Tendsto step atTop (𝓝[>] 0)) (hl : P (ring c i o) ≤ R)
    (ha : ∀ x, Blend.Prepared R G.vacuum x →
      Plan P (ray G.vacuum x) G.vacuum κ step (ball c b) (ring c i o)) :
    Blend.Affine R G.vacuum (mass P G.vacuum κ step (ball c b) (ring c i o)) := by
  refine ⟨fun _ _ ht => mass_scale ht _,?_⟩
  intro x y u v hx hy hu hv e
  have he : Four R x y u v G.vacuum := ⟨e,tested hΩ hx,tested hΩ hy,tested hΩ hu,tested hΩ hv⟩
  exact mass_pair h hΩ hw ho g hs (ha _ hx) (ha _ hy) (ha _ hu) (ha _ hv) (he.mono hΩ hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
end
