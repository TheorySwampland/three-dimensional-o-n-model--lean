module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Flux
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform upper bounds on increments of the signed density flux on each
coordinate line. Only the endpoint component in the direction of that line
needs to be monotone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Function Set Transport Heat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
  {μ : Measure (ι → ℝ)} {p : (ι → ℝ) → ℝ}
  {S T : (ι → ℝ) → (ι → ℝ)} {r R : ℝ → ℝ} {L : ℝ}
local notation "E" => (ι → ℝ)

/-- The signed density flux through a coordinate section. -/
def flux (p : E → ℝ) (T : E → E) (r : ℝ → ℝ) (i : ι) (x : E) : ℝ :=
  p x * r (x i - T x i)

/-- The ordinary derivative of the signed flux divided by the density. -/
def change (S T : E → E) (r R : ℝ → ℝ) (i : ι) (x : E) : ℝ :=
  r (x i - T x i) * S x i + R (x i - T x i) * (1 - jac T x i i)

omit [Fintype ι] in
theorem update_mono (hT : Endpoint (Icc 0 d) T) {x : E} (hx : x ∈ Icc 0 d)
    {i : ι} {a b : ℝ} (ha : a ∈ Icc 0 (d i)) (hb : b ∈ Icc 0 (d i)) (hab : a ≤ b) :
    T (update x i a) i ≤ T (update x i b) i :=
  hT.mono _ (update_mem hx ha) _ (update_mem hx hb) i
    (fun j hj => by rw [update_of_ne hj, update_of_ne hj]) (by simpa)

theorem flux_increment (hp : HasDensity (Icc 0 d) p μ) (hs : LogSlope d p S)
    (hT : Endpoint (Icc 0 d) T) (hr : Response r R L) (i : ι) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc 0 d, ∀ a ∈ Icc 0 (d i), ∀ b ∈ Icc 0 (d i), a ≤ b →
      flux p T r i (update x i b) - flux p T r i (update x i a) ≤ M * (b - a) := by
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.continuousOn
  have hS : ContinuousOn (fun x => S x i) (Icc 0 d) := (continuous_apply i).comp_continuousOn hs.cont
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hp.continuousOn.mul hS)
  have hL : 0 ≤ L := (abs_nonneg _).trans (hr.bound 0)
  refine ⟨|P| + |D| * L, by positivity, fun x hx a ha b hb hab => ?_⟩
  have h1 (t : ℝ) (ht : t ∈ Icc 0 (d i)) : HasDerivWithinAt
      (fun z => p (update x i z)) (p (update x i t) * S (update x i t) i) (Icc 0 (d i)) t := by
    simpa only [update_idem, update_self] using hs.deriv _ (update_mem hx ht) i
  have h2 := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le h1
    (C := |D|) (fun t ht => (hD _ (update_mem hx ht)).trans (le_abs_self D)) ha hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h2
  simp only [flux, update_self]
  have h3 := (hP _ (update_mem hx hb)).trans (le_abs_self P)
  rw [Real.norm_eq_abs] at h3
  exact hr.flux hab (update_mono hT hx ha hb hab) (hp.pos _ (update_mem hx hb)).le
    ((le_abs_self _).trans h3) h2

/-- The lower face contributes a nonpositive flux and the upper face a
nonnegative one. -/
theorem flux_boundary (hd : ∀ j, 0 < d j) (hp : HasDensity (Icc 0 d) p μ)
    (hT : Endpoint (Icc 0 d) T) (hr : Response r R L) (i : ι) (x : E) (hx : x ∈ Icc 0 d) :
    flux p T r i (update x i 0) ≤ flux p T r i (update x i (d i)) := by
  have h0 := update_mem (i := i) hx (left_mem_Icc.mpr (hd i).le)
  have h1 := update_mem (i := i) hx (right_mem_Icc.mpr (hd i).le)
  simp only [flux, update_self]
  refine le_trans (b := 0) (mul_nonpos_of_nonneg_of_nonpos (hp.pos _ h0).le ?_)
    (mul_nonneg (hp.pos _ h1).le ?_)
  · exact (hr.mono (sub_nonpos.mpr ((hT.mapsTo h0).1 i))).trans_eq hr.zero
  · exact hr.zero.symm.trans_le (hr.mono (sub_nonneg.mpr ((hT.mapsTo h1).2 i)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
