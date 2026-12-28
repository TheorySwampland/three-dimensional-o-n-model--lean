module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Composition

/-! Agreement to every prescribed power at large fixed cutoffs. The
arguments themselves can depend on the cutoff. This allows the same
estimate to pass through finite compositions and products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def Agree (l : Filter ι) (a : ι → ℝ) (f g : ℕ → ι → E) : Prop :=
  ∀ N : ℕ, ∀ᶠ m in atTop, (fun i => f m i - g m i) =O[l] fun i => a i ^ N

def values (p : Family ι X E) (y : ℕ → ι → X) (m : ℕ) := jet p m (y m)

namespace Agree

variable {f g h f' g' : ℕ → ι → E}

section
omit [NormedSpace ℝ E]

theorem eq (e : ∀ m, f m =ᶠ[l] g m) : Agree l a f g := by
  intro N
  refine Eventually.of_forall fun m => IsBigO.of_bound 0 ?_
  filter_upwards [e m] with i hi
  rw [hi, sub_self, norm_zero, zero_mul]

theorem refl (f : ℕ → ι → E) : Agree l a f f := eq fun _ => EventuallyEq.rfl

theorem symm (h₁ : Agree l a f g) : Agree l a g f := by
  intro N
  filter_upwards [h₁ N] with m hm
  exact hm.neg_left.congr_left fun _ => neg_sub _ _

theorem trans (h₁ : Agree l a f g) (h₂ : Agree l a g h) : Agree l a f h := by
  intro N
  filter_upwards [h₁ N, h₂ N] with m hm hn
  exact (hm.add hn).congr_left fun _ => sub_add_sub_cancel _ _ _

theorem add (h₁ : Agree l a f g) (h₂ : Agree l a f' g') : Agree l a (f+f') (g+g') := by
  intro N
  filter_upwards [h₁ N, h₂ N] with m hm hn
  exact (hm.add hn).congr_left fun _ => sub_add_sub_comm _ _ _ _

theorem sub (h₁ : Agree l a f g) (h₂ : Agree l a f' g') : Agree l a (f-f') (g-g') := by
  intro N
  filter_upwards [h₁ N, h₂ N] with m hm hn
  exact (hm.sub hn).congr_left fun _ => sub_sub_sub_comm _ _ _ _

theorem of_scale (h₁ : Agree l a f g) {w : ι → ℝ} (hw : a =O[l] w) :
    Agree l w f g := by
  intro N
  filter_upwards [h₁ N] with m hm
  exact hm.trans (hw.pow N)

theorem reindex (h₁ : Agree l a f g) {t : κ → ι} (ht : Tendsto t b l) :
    Agree b (a ∘ t) (fun m => f m ∘ t) (fun m => g m ∘ t) := by
  intro N
  filter_upwards [h₁ N] with m hm
  exact hm.comp_tendsto ht

end

theorem linear (h₁ : Agree l a f g) (L : E →L[ℝ] F) :
    Agree l a (fun m i => L (f m i)) (fun m i => L (g m i)) := by
  intro N
  filter_upwards [h₁ N] with m hm
  exact ((L.isBigO_comp _ l).trans hm).congr_left fun _ => map_sub _ _ _

theorem values_left (h₁ : Agree l a f g) {r : Family ι E F}
    (hr : BoundedCoeff l r) (ha : Tendsto a l (𝓝 0))
    (hf : ∀ᶠ m in atTop, f m =O[l] a) (hg : ∀ᶠ m in atTop, g m =O[l] a) :
    Agree l a (values r f) (values r g) := by
  intro N
  filter_upwards [h₁ N, hf, hg] with m hm hi hj
  exact (hr.jet_sub m (hi.trans_tendsto ha) (hj.trans_tendsto ha)).trans hm

omit [NormedSpace ℝ E] in
theorem bound (h₁ : Agree l a f g) (hg : ∀ᶠ m in atTop, g m =O[l] a) :
    ∀ᶠ m in atTop, f m =O[l] a := by
  filter_upwards [h₁ 1, hg] with m hm hi
  simp only [pow_one] at hm
  exact (hm.add hi).congr_left fun _ => sub_add_cancel _ _

end Agree

variable {y : ℕ → ι → X}

theorem values_linear (L : E →L[ℝ] F) (p : Family ι X E) (y : ℕ → ι → X) :
    values (fun i => L.compFormalMultilinearSeries (p i)) y =
      fun m i => L (values p y m i) := by
  funext m i
  exact Secant.linear_jet L p m (y m) i

theorem values_sub (p q : Family ι X E) (y : ℕ → ι → X) :
    values (p-q) y = values p y - values q y := by
  funext m i
  simp only [values, jet_eq_sum, term, Pi.sub_apply, FormalMultilinearSeries.sub_apply,
    _root_.sub_apply, sum_sub_distrib]

theorem values_add (p q : Family ι X E) (y : ℕ → ι → X) :
    values (p+q) y = values p y + values q y := by
  funext m i
  simp only [values, jet_eq_sum, term, Pi.add_apply, FormalMultilinearSeries.add_apply,
    _root_.add_apply, sum_add_distrib]

theorem values_centered (p : Family ι X E) (y : ℕ → ι → X) :
    values (fun i => centered (p i)) y =
      values p y - (fun _ i => origin (p i)) := by
  funext m i
  change (centered (p i)).partialSum (m+1) (y m i) =
    (p i).partialSum (m+1) (y m i) - origin (p i)
  rw [partialSum_split (p i), add_sub_cancel_left]

theorem values_bound (hp : BoundedCoeff l p) (ha : Tendsto a l (𝓝 0))
    (ho : (fun i => origin (p i)) =O[l] a) (hy : ∀ᶠ m in atTop, y m =O[l] a) :
    ∀ᶠ m in atTop, values p y m =O[l] a := by
  filter_upwards [hy] with m hm
  have hv := (centered_jet hp (hm.trans_tendsto ha) m).trans hm.norm_left
  exact (ho.add hv).congr_left fun _ => (partialSum_split _ _ _).symm

theorem values_comp {r : Family ι E F} (hp : BoundedCoeff l p) (hr : BoundedCoeff l r)
    (h₀ : ∀ s, p s 0 = 0) (ha : Tendsto a l (𝓝 0))
    (hy : ∀ᶠ m in atTop, y m =O[l] a) :
    Agree l a (values r (values p y)) (values (fun t => (r t).comp (p t)) y) := by
  intro N
  filter_upwards [hy, eventually_ge_atTop N] with m hm hn
  exact (hp.compose hr h₀ (hm.trans_tendsto ha) m).trans (power hm ha (Nat.le_succ_of_le hn))

theorem values_close (h : Close l a p q) (ha : Tendsto a l (𝓝 0))
    (hy : ∀ᶠ m in atTop, y m =O[l] a) :
    Agree l a (values p y) (values q y) := by
  intro N
  filter_upwards [hy] with m hm
  exact h.evaluate tendsto_id (hm.trans_tendsto ha) m N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
