module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply one-dimensional sampling and polarization to the gate error.
Both endpoints lie in the same neighborhood of physical fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

variable {τ : Rates} {σ μ : ℝ}


def Compare (A : ℝ) :=
  ∀ {f g : Point 2 → ℝ} {B D ℓ : ℝ} {m : ℕ}, ContDiff ℝ ∞ f →
    ContDiff ℝ ∞ g → 1 ≤ ℓ → Polar.High 7 f D → Polar.High 7 g D →
    Polar.Small (f-g) (B/ℓ^(7*m)) → ∀ j ≤ 6, ∀ v : Fin j → Point 2, (∀ i, ‖v i‖ ≤ 1) →
      |iteratedFDeriv ℝ j f 0 v - iteratedFDeriv ℝ j g 0 v| ≤ A * (B+(D+D))/ℓ^m

theorem Stage.error {X : Choice T 8 p C} (h : Stage F X τ M B a q₀ H) (hD : 1 ≤ D)
    (hB : B ∈ Icc (1/2:ℝ) 10) (hd : Range B 1 L c x (τ.b_f*M/100))
    (hℓ : 10^4 ≤ ℓ) (ht : ℓ^2 ≤ L) (hc : ‖c‖ ≤ ℓ/10^4) (hx : ‖x‖ ≤ ℓ/10^4)
    {q : Point 2 → Point 2 → ℝ} (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hs : ∀ v, ‖v‖ ≤ 1 → Shape B 1 L c (q v)) (hj : Directions 14 D B q)
    (hg : Test B x g) (i : Fin 3) (hk : k ≤ 6) (v : Fin k → Point 2)
    (hv : ∀ i, ‖v i‖ ≤ 1)
    (hA : 1 ≤ A) (hC : Compare A) (hK : 1 ≤ K)
    (he : ∀ y, ‖y‖ ≤ 1 → |read F (band τ M) (q y) g i -
      read F (shrink (band τ M) ℓ) (q y) g i| ≤ K*a^2*L^P/ℓ^(7*m)) :
    |iteratedFDeriv ℝ k (fun y => read F (band τ M) (q y) g i) 0 v -
      iteratedFDeriv ℝ k (fun y => read F (shrink (band τ M) ℓ) (q y) g i) 0 v| ≤
      A*(K+(pairFee X D H+pairFee X D H))*a^2*L^(max P (pairPower T 8))/ℓ^m := by
  let f := fun y => read F (band τ M) (q y) g i
  let g' := fun y => read F (shrink (band τ M) ℓ) (q y) g i
  have hρ := h.original.basic.2.2.1
  have hF := frame_bound h.original.packet
  have h₀ : ContDiff ℝ ∞ f := by
    have heq : f = observe F (band τ M) q g (fun _ => 1) i :=
      funext fun y => (read_one F _ (q y) g i).symm
    rw [heq]
    exact h.regular hd.positive hq hg (fun _ => 1) i
  have h₁ : ContDiff ℝ ∞ g' := by
    have hc := (hg.continuous hd.positive).comp
      ((continuous_const (y := B⁻¹)).smul (continuous_id : Continuous (fun y : Point 2 => y)) : Continuous (fun y : Point 2 => B⁻¹ • y))
    change Continuous (fun x : Point 2 => g (B • (B⁻¹ • x))) at hc
    have hc' : Continuous g := by
      simpa only [Unit.test,Function.comp_def,smul_inv_smul₀ hd.positive.ne'] using hc
    let b := BoundedContinuousFunction.mkOfBound (⟨g,hc'⟩ : C(Point 2,ℝ)) 2 (fun y z => by
      change dist (g y) (g z) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub ..).trans (by linarith only [hg.bounded y,hg.bounded z]))
    exact smooth_fixed _ _ T.optic.free hρ hF (show 0 < ℓ by linarith only [hℓ]) hq b i
  have hj' : Directions 8 D B q := fun r hr j hj₁ hj₂ => hj r hr j hj₁ (by omega)
  have hh y (hy : ‖y‖ ≤ 1) u (hu : ‖u‖ ≤ 1) :=
    h.both hD hB hd hℓ ht hc hx hq (hs y hy) (limits hj' y hy) hg i
      (k := 7) le_rfl (fun _ => u) (fun _ => hu)
  refine (hC h₀ h₁ (by linarith only [hℓ] : 1 ≤ ℓ)
    (fun y hy u hu => (hh y hy u hu).1) (fun y hy u hu => (hh y hy u hu).2) he k hk v hv).trans ?_
  have hr := zero_le_one.trans hA
  have hz := zero_le_one.trans hK
  have hu : 0 ≤ pairFee X D H := (gate_pos X hD h.price).le.trans (le_max_left ..)
  have hl := zero_lt_one.trans_le hd.size
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by linarith only [hℓ]) _)
  rw [mul_assoc A, mul_assoc A,add_mul,add_mul,add_mul,add_mul]
  gcongr <;> first | exact hd.size | exact le_max_left .. | exact le_max_right ..

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
