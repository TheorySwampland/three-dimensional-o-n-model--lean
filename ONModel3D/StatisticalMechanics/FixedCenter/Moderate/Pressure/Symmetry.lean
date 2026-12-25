module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Shift
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Gap
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity

/-! Totals over the pendants and exchanges of two axes for the torus with pendants, and the relation
of the planar excess to the square of one outer coordinate, moderate.md, section 6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange mean_const_mul mean_sub mean_const mean_mono)
open Large.Response (swapSpin swapSpin_apply)
open Compare (continuous_coord continuous_pendant)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {β s h : ℝ} {p : Site →+ T}
  {a b c d : Fin N}

/-- The total of the field coordinate over the pendants. -/
def field (a : Fin N) (σ : Vertex T → Spin N) : ℝ := ∑ x, (σ (.inr x)).val a

/-- The total planar length over the pendants. -/
def plane (a b : Fin N) (σ : Vertex T → Spin N) : ℝ := ∑ x, planar a b (σ (.inr x))

omit [AddCommGroup T] in
theorem continuous_field (a : Fin N) : Continuous (field (T := T) a) :=
  continuous_finsetSum _ fun _ _ => continuous_coord _ a

omit [AddCommGroup T] in
theorem continuous_square (c : Fin N) : Continuous (square (T := T) c) :=
  continuous_finsetSum _ fun _ _ => (continuous_coord _ c).pow 2

omit [AddCommGroup T] in
theorem continuous_plane (a b : Fin N) : Continuous (plane (T := T) a b) :=
  continuous_finsetSum _ fun _ _ =>
    ((continuous_coord _ a).pow 2).add ((continuous_coord _ b).pow 2)

theorem mean_finset {I L : Type} [Fintype I] {H : (I → Spin N) → ℝ} (hH : Continuous H)
    (S : Finset L) {F : L → (I → Spin N) → ℝ} (hF : ∀ l, Continuous (F l)) :
    mean H (fun σ => ∑ l ∈ S, F l σ) = ∑ l ∈ S, mean H (F l) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mean_const hH 0
  | @insert l S hl ih =>
    simp only [Finset.sum_insert hl]
    rw [LayerBridge.Capacity.mean_add _ (hF l) (continuous_finsetSum _ fun l _ => hF l) hH, ih]

/-- A sum over the pendants has the mean of one term times the volume. -/
theorem mean_total {f : Spin N → ℝ} (hf : Continuous f) :
    mean (pendantAction β p a b s h) (fun σ => ∑ x : T, f (σ (.inr x))) =
      Fintype.card T * mean (pendantAction β p a b s h) fun σ => f (σ (.inr 0)) := by
  rw [mean_finset (F := fun (x : T) (σ : Vertex T → Spin N) => f (σ (.inr x)))
    (continuous_pendant β p a b s h) _ fun x => hf.comp (continuous_apply (Sum.inr x))]
  simp [Compare.mean_pendant_site β p s h a b _ f]

/-- Two axes can be exchanged when the action does not tell them apart. -/
theorem mean_swap (hc : c ≠ a) (hd : d ≠ a) (hs : s = 0 ∨ c ≠ b ∧ d ≠ b)
    (F : (Vertex T → Spin N) → ℝ) :
    mean (pendantAction β p a b s h) (fun σ => F fun i => swapSpin c d (σ i)) =
      mean (pendantAction β p a b s h) F := by
  let S (σ : Vertex T → Spin N) : Vertex T → Spin N := fun i => swapSpin c d (σ i)
  have hm : MeasurePreserving S (prior (Vertex T) N) (prior (Vertex T) N) :=
    measurePreserving_pi (fun _ => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => swapSpin c d) (fun _ => rotateSpin_measurePreserving _)
  have he (σ : Vertex T → Spin N) :
      pendantAction β p a b s h (S σ) = pendantAction β p a b s h σ := by
    have h1 : exchange source (sink p) (strength β) (S σ) =
        exchange source (sink p) (strength β) σ := by
      refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
      exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap c d)).inner_map_map _ _
    have h2 (x : Vertex T) : (S σ x).val a = (σ x).val a := by
      rw [swapSpin_apply, Equiv.swap_apply_of_ne_of_ne hc.symm hd.symm]
    rw [pendantAction, pendantAction, h1]
    simp only [h2]
    rcases hs with rfl | ⟨hcb, hdb⟩
    · simp
    · have h3 (x : Vertex T) : planar a b (S σ x) = planar a b (σ x) := by
        rw [planar, planar, h2, swapSpin_apply, Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm]
      simp only [h3]
  have hS : MeasurableEmbedding S :=
    (Homeomorph.piCongrRight fun _ : Vertex T => swapSpin c d).measurableEmbedding
  rw [mean, mean]
  congr 1
  refine Eq.trans ?_ (hm.integral_comp hS fun σ => F σ * Real.exp (pendantAction β p a b s h σ))
  exact integral_congr_ae (.of_forall fun σ => by simp only [he]; rfl)

theorem mean_square_swap (hc : c ≠ a) (hd : d ≠ a) (hs : s = 0 ∨ c ≠ b ∧ d ≠ b) :
    mean (pendantAction β p a b s h) (fun σ => (σ (.inr 0)).val c ^ 2) =
      mean (pendantAction β p a b s h) fun σ => (σ (.inr 0)).val d ^ 2 := by
  have := mean_swap (β := β) (p := p) (h := h) hc hd hs fun σ => (σ (.inr 0)).val d ^ 2
  simpa only [swapSpin_apply, Equiv.swap_apply_right] using this

omit [AddCommGroup T] in
theorem square_swap (σ : Vertex T → Spin N) :
    square d (fun i => swapSpin c d (σ i)) = square c σ := by
  simp only [square, swapSpin_apply, Equiv.swap_apply_right]

/-- The variances of the squares of all outer coordinates agree. -/
theorem covariance_square_swap (hc : c ≠ a) (hd : d ≠ a) (hs : s = 0 ∨ c ≠ b ∧ d ≠ b) :
    covariance (pendantAction β p a b s h) (square c) (square c) =
      covariance (pendantAction β p a b s h) (square d) (square d) := by
  have h1 := mean_swap (β := β) (p := p) (h := h) hc hd hs (square d)
  have h2 := mean_swap (β := β) (p := p) (h := h) hc hd hs fun σ => square d σ * square d σ
  simp only [square_swap] at h1 h2
  rw [covariance, covariance, h1, h2]

/-- The outer axes. -/
def outer (a b : Fin N) : Finset (Fin N) := (Finset.univ.erase b).erase a

theorem mem_outer : c ∈ outer a b ↔ c ≠ a ∧ c ≠ b := by simp [outer]

theorem card_outer (hab : a ≠ b) : ((outer a b).card : ℝ) = (N : ℕ) - 2 := by
  have h1 : a ∈ (Finset.univ : Finset (Fin N)).erase b :=
    Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
  have h2 : 1 < (N : ℕ) := by
    have := a.isLt
    have := b.isLt
    have := Fin.val_ne_of_ne hab
    omega
  rw [outer, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ b),
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  norm_num
  ring

omit [AddCommGroup T] in
theorem plane_eq (hab : a ≠ b) (σ : Vertex T → Spin N) :
    plane a b σ = Fintype.card T - ∑ k ∈ outer a b, square k σ := by
  simp only [plane, Compare.planar_eq hab, square, outer, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm]

/-- The planar length in terms of one outer coordinate. -/
theorem mean_planar (hab : a ≠ b) (hc : c ∈ outer a b) :
    mean (pendantAction β p a b s h) (fun σ => planar a b (σ (.inr 0))) =
      1 - ((N : ℕ) - 2) * mean (pendantAction β p a b s h) fun σ => (σ (.inr 0)).val c ^ 2 := by
  have hH := continuous_pendant β p a b s h (N := N)
  have hq (k : Fin N) : Continuous fun σ : Vertex T → Spin N => (σ (.inr 0)).val k ^ 2 :=
    (continuous_coord _ k).pow 2
  simp only [Compare.planar_eq hab]
  rw [mean_sub _ continuous_const (continuous_finsetSum _ fun k _ => hq k) hH, mean_const hH,
    mean_finset hH _ fun k => hq k]
  refine congrArg (1 - ·) ?_
  change ∑ k ∈ outer a b, _ = _
  rw [← card_outer hab, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun k hk => mean_square_swap (mem_outer.mp hk).1 (mem_outer.mp hc).1
    (.inr ⟨(mem_outer.mp hk).2, (mem_outer.mp hc).2⟩)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
