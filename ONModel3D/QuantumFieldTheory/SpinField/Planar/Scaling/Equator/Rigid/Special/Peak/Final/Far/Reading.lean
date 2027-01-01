module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Limits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Preparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the lattice site closest to the magnetic mark while retaining the physical scalar at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open Source.Lattice (Units scalePrice stretch lengthCost sourcePrice fieldCost chartDecay)
open Equator.Quiet.Profile.Insertion (cut cut_mem Edge)
variable {c y p₀ : Point 2} {σ m : ℝ}

open Equator.Quiet.Profile.Transport
variable {S₀ : Schedule ν B} {n k₀ : ℕ} {W₀ : Lattice.Window}
    {B₀ C₀ D₀ R₀ E : ℝ}

open scoped Topology
variable {v₁ : Ultrafilter ℕ} {G : ℕ → Frame} {w₁ : ℕ → Lattice.Window}
    {m₁ q₁ a₁ : ℕ → ℝ} {g₁ : Primitive.Control}

def Reading (F : Frame) (w : Lattice.Window) (L m a : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ σ ∈ Icc (exp (-m)) (exp m),
    ∀ y : Point 2, exp (4000*m) ≤ ‖y‖ → ‖y‖ ≤ 16*L →
      ∀ x : Point 2, ‖x+y‖ ≤ 1 →
      let f := field F w.f t σ y
      |cov F f (F.insert w.u 0 f (length t σ y)) (F.point x)| ≤
        a * 4000 * exp (4000*m) * (1+‖y‖)^(-3-(1/8:ℝ))

theorem read (hν : IsFreeBoundaryState betaChi F.ν) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hA : IsBoundedObservable F.A) (hb : scalePrice F.ν B₀) (hmesh : 1 ≤ F.ρ*exp F.t)
    (ha : 0 < a) (hm : 1 ≤ m) (hd : d ≤ 1/32) (hM : 0 ≤ M) (hl : 18 ≤ exp (d*M))
    (hL : W₀.L = exp (2*d*M)) (hf : 1 ≤ W₀.f)
    (h : ∀ R ∈ Icc (exp (2000*m)) (4*W₀.L), 8*log R ≤ M/2 → exp (2*m) ≤ R^(1/1000:ℝ) →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ σ ∈ Icc (exp (-m)) (exp m),
      ∀ c : Point 2, ‖c‖ ≤ 2 → ∀ y : Point 2, ‖y‖ ≤ F.ρ → ∀ z, ‖F.position z‖ = R →
      |cov F (field F W₀.f t σ c) (F.point y)
        (Cloud.leg F a W₀.u z (field F W₀.f t σ c) (length t σ c))| ≤ R^(-(25/8:ℝ))) :
    Reading F W₀ (exp (d*M)) m a := by
  intro t ht σ hs y hy hu x hx f
  obtain ⟨z,R,hz⟩ := locate hρ.2 hmesh hx
  have he := hz.radius hm hy
  have hr : 4 ≤ R := by linarith only [hm,he,add_one_le_exp (2000*m)]
  obtain ⟨h₁,h₂⟩ := hz.bound hd hM hl hu (by linarith only [hr])
  rw [← hL] at h₁
  have hp := transfer (z := z) (x := x) (y := y) (u := W₀.u) hν hρ.1 hA hb
    (Far.units hm ht hs) ht.1 (zero_lt_one.trans_le hf) ha
  unfold f
  rw [hp]
  exact hz.finish ha hm hr (h R ⟨he,h₁⟩ h₂ (hz.scale hm hy) t ht σ hs _ hz.small _ hz.offset _ hz.distance)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
