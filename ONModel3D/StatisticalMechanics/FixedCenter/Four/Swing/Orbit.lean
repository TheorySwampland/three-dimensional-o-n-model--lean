module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Radius
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Origin

/-! The complex readings have bounded velocities on the prescribed support. Their moduli, hence the pressure, remain Lipschitz through a zero of a spin or central coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open Rotation (turn snapshot rate)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

theorem mixed_bound {K : ℝ} {q : Base N V E} (hq : Flow.Bounded K q) (i : Side E) :
    ‖Rotation.mixed G q i‖ ≤ 2 * |K| := by
  have h (p r : Bool) :
      ‖G.A q.1 (corner G.u G.v i) p * conj (q.2 (i.1,r))‖ ≤ |K| := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Elevate.norm_A G _ _ _)).trans
      ((hq _).trans (le_abs_self _))
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add (h false true) (h true false))

def reading (s : ℝ) (x : Snapshot N V E) (e : Leaf.Bond E) :=
  if e.2 then G.drift x.1 (e.1,true) else G.Z x.1 s x.2 (e.1,true)

def velocity (s : ℝ) (x : Snapshot N V E) (e : Leaf.Bond E) :=
  if e.2 then -Rotation.mixed G x.1 e.1 else -((s : ℂ) * Rotation.mixed G x.1 e.1)

theorem reading_norm (s : ℝ) (x : Snapshot N V E) (e : Leaf.Bond E) :
    ‖reading G s x e‖ = radii G s x e := by
  rcases e with ⟨i,p⟩
  cases p <;> rfl

theorem deriv_reading (s : ℝ) (x : Snapshot N V E) (e : Leaf.Bond E) (θ : ℝ) :
    HasDerivAt (fun φ => reading G s (snapshot G φ x) e)
      (velocity G s (snapshot G θ x) e) θ := by
  rcases e with ⟨i,p⟩
  cases p
  · exact Rotation.deriv_Z G s x θ i
  exact Rotation.deriv_drift G x.1 θ i

def limit (s K : ℝ) : ℝ≥0 := ⟨max 1 |s| * (2 * |K|),by positivity⟩

theorem velocity_bound (s : ℝ) {K : ℝ} {x : Snapshot N V E} (hx : Flow.Bounded K x.1)
    (e : Leaf.Bond E) : ‖velocity G s x e‖₊ ≤ limit s K := by
  change ‖velocity G s x e‖ ≤ max 1 |s| * (2 * |K|)
  unfold velocity
  split
  · rw [norm_neg]
    exact (mixed_bound G hx e.1).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (le_max_right _ _) (mixed_bound G hx e.1) (norm_nonneg _)
    (zero_le_one.trans (le_max_left _ _))

theorem reading_lipschitz {s K : ℝ} {x : Snapshot N V E} (h : Good G s K x)
    (e : Leaf.Bond E) :
    LipschitzOnWith (limit s K) (fun φ => reading G s (snapshot G φ x) e)
      (Set.Icc (0:ℝ) (π/2)) :=
  (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun θ => velocity G s (snapshot G θ x) e)
    (fun θ _ => (deriv_reading G s x e θ).hasDerivWithinAt)
    (fun θ hθ => velocity_bound G s (x := snapshot G θ x) (h θ hθ).1 e)

variable [Fintype E]

theorem radii_lipschitz {s K : ℝ} {x : Snapshot N V E} (h : Good G s K x) :
    LipschitzOnWith (limit s K) (fun φ => radii G s (snapshot G φ x))
      (Set.Icc (0:ℝ) (π/2)) := by
  refine LipschitzOnWith.of_dist_le_mul fun θ hθ φ hφ =>
    (dist_pi_le_iff (by positivity)).mpr fun e => ?_
  rw [← reading_norm, ← reading_norm]
  refine (dist_norm_norm_le _ _).trans ?_
  rw [← dist_eq_norm]
  exact (reading_lipschitz G h e).dist_le_mul _ hθ _ hφ

theorem uniform_lipschitz [Fintype V] (t : E → ℝ) {s : ℝ} (hs : 0 < s) (K : ℝ) :
    ∃ L, ∀ x : Snapshot N V E, Good G s K x →
      LipschitzOnWith L (fun φ => G.gain t s (snapshot G φ x)) (Set.Icc (0:ℝ) (π/2)) := by
  obtain ⟨L,hL⟩ := pressure_lipschitz G t hs K
  refine ⟨L * limit s K,fun x hx => ?_⟩
  have h := hL.comp (radii_lipschitz G hx) (fun _ hθ => box_mem G hx hθ)
  simpa only [Function.comp_def,pressure_radii] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing
end
