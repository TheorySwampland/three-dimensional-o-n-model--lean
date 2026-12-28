module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Visit

/-! The stationary letter drift from the interior estimates for the
two finite detector supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open Reference
open scoped Classical

variable {ι E J K A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {a : ι → ℝ} {y : ι → E} {u : Expansion ι A E}
    {t : ι → Table A} {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}

/-- A cylinder error is read by one of the seminorms on the joint
potential and functional error. The index may depend on the degree. -/
def Tests (l : Filter ι) (y : ι → E) (t : ι → Table A) (u : Expansion ι A E)
    (d : ℕ → J → ι → ℝ) (S : Finset Site) : Prop :=
  ∀ x : ↥S → A, ∀ᶠ m in atTop, ∃ j, (fun s => jet (u S x) m y s - t s S x) =O[l] d m j

/-- High fixed orders control every bounded test on a fixed cylinder.
Each degree uses only finitely many applications of the interior estimate. -/
theorem Tests.accurate {S : Finset Site} (h : Tests l y t u d S) (ha : PositiveScale l a)
    (hi : ∀ᶠ m in atTop, Interior l a m (d m) (r m)) : Accurate l y a t u S := by
  intro x R
  filter_upwards [h x, hi, eventually_ge_atTop R] with m hm he hR
  obtain ⟨j, hj⟩ := hm
  refine (hj.trans (he.bound ha j)).trans ?_
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one] with s hs hu
  rw [Real.norm_of_nonneg (pow_nonneg hs.le _)]
  exact pow_le_pow_of_le_one hs.le hu hR

variable [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {H : Type*} [NormedAddCommGroup H] {b : ℕ} {T : Channel b A} {X : Detector A E}
    {h : E → H} {U : E → Reader A} {G : E → Source} {p : E → Table A}
    {z : ι → E} {w : ι → ℝ} {f : ι → FormalMultilinearSeries ℝ E E}

/-- Both adjacent readings come from one actual expansion and the same
stationary law selected by the channel. -/
theorem drift_of_cylinders (F : Family T X h U G p) (hz : Tendsto z l (𝓝 0))
    (he : ∀ᶠ s in l, h (z s) = 0) (hs : Small l y w) (hw : ∀ᶠ s in l, 0 < w s)
    {M N : ℕ} (hN : 0 < N) (hM : N ≤ M)
    (hi : ∀ᶠ m in atTop, Interior l (scale y w M) m (d m) (r m))
    (h₀ : Tests l y (p ∘ z) u d X.sites)
    (h₁ : Tests l y (p ∘ z) u d (T.support X.sites))
    (hf : ∀ᶠ s in l, f s = (X.pull T).series u s - X.series u s)
    (hb : BoundedCoeff l f) (k : ℕ) :
    jet f k y =O[l] error y w k N := by
  have ha := hs.positive hw (hN.trans_le hM)
  exact (F.mixed hz he (h₀.accurate ha hi) (h₁.accurate ha hi) hf).drift hb hs hM k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
