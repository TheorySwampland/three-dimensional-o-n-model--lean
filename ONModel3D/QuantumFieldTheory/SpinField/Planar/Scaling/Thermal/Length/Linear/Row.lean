module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Cover

/-! Single endpoint tests in an unweakened neighborhood of a free
box. All endpoint changes use the same residual graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {β K : ℝ} {N r t B L i : ℕ} {z u : Site} {a b : ↥(box N)}
  {q : ↥(box N) → ℝ}

def mean (hb : 0 ≤ β) (q : ↥(box N) → ℝ) (a : ↥(box N)) (z : Site) (t : ℕ) : ℝ :=
  (∑ v ∈ box t, response (freeGraph hb (box N)) q a (place N z v)) / (box t).card

theorem mean_nonneg (hb : 0 ≤ β) : 0 ≤ mean hb q a z t :=
  div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) (Nat.cast_nonneg _)

theorem mean_shift (hb : 0 ≤ β) (q : ↥(box N) → ℝ) (a : ↥(box N))
    (hB : 1 ≤ B) (ht : t ≤ B*r) (hu : ‖u‖ + r ≤ t) :
    mean hb q a (z+u) r ≤ (B:ℝ)^3 * mean hb q a z t := by
  let G := freeGraph hb (box N)
  have hsum : (∑ v ∈ box r, response G q a (place N (z+u) v)) ≤
      ∑ v ∈ box t, response G q a (place N z v) := by
    refine Finset.sum_le_sum_of_injOn (fun v => u+v)
      (fun _ _ _ _ h => add_left_cancel h) ?_ (fun v _ => ?_) (fun _ _ _ => response_nonneg ..)
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact mem_box_norm.mpr ((norm_add_le _ _).trans
        ((add_le_add le_rfl (mem_box_norm.mp hv)).trans hu))
    · simp only [place,add_assoc,le_refl]
  have hv (n : ℕ) : 0 < ((box n).card : ℝ) := by rw [Pressure.box_card]; positivity
  unfold mean
  rw [← mul_div_assoc,div_le_div_iff₀ (hv _) (hv _)]
  exact (mul_le_mul hsum (volume hB ht) (hv _).le
    (Finset.sum_nonneg fun _ _ => response_nonneg ..)).trans_eq (by unfold G; ring)

structure Clear (q : ↥(box N) → ℝ) (z : Site) (t : ℕ) : Prop where
  nonneg : 0 ≤ q
  upper : q ≤ 1
  room : ∀ x ∈ box t, z+x ∈ box N
  intact : ∀ x, cube z t x → q x = 1

theorem cube_shift (hu : ‖u‖ + r ≤ t) (hx : cube (z+u) r a) : cube z t a := by
  rw [cube,mem_box_norm,show a.val-z = u + (a.val-(z+u)) by abel]
  exact (norm_add_le _ _).trans ((add_le_add le_rfl (mem_box_norm.mp hx)).trans hu)

theorem Clear.shift (h : Clear q z t) (hu : ‖u‖ + r ≤ t) : Clear q (z+u) r := by
  refine ⟨h.nonneg,h.upper,fun x hx => ?_,fun x hx => h.intact x (cube_shift hu hx)⟩
  rw [add_assoc]
  exact h.room _ (mem_box_norm.mpr ((norm_add_le _ _).trans
    ((add_le_add le_rfl (mem_box_norm.mp hx)).trans hu)))

/-- The zero-field one-root bound. V can be any common upper
bound for the other row on the triple cube. -/
def Root (hb : 0 ≤ β) (K : ℝ) (N L i : ℕ) : Prop :=
  let G := freeGraph hb (box N)
  ∀ q z, Clear q z (L*2^i) → ∀ a b : ↥(box N),
    ¬ cube z (L*2^i) a → ¬ cube z (L*2^i) b → ∀ V : ℝ, 0 ≤ V →
      (∀ x, cube z (3*2^i) x → response G q b x ≤ V) →
        (visit G q a b (cube z (2^i))).toReal * g β i ≤
          K * mean hb q a z (3*2^i) * V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear
