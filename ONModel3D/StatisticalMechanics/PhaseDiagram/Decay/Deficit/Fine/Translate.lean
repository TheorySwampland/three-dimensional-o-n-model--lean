module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.ChoiceBox
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Operator

/-! Average the mixed differences over fixed even offsets to recover the
original action on parity cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {r k : ℕ} {D U : Finset (Fin r)} {o : Site} {d : Fin r → ℕ}
  {H : Fin r → Site → Site → ℝ} {b : ℝ}

open Table.Partition

/-- Every genuine row endpoint gives an even offset in the prescribed box. -/
theorem cell_offset {x y : Fin r → Site}
    (hy : y ∈ Fintype.piFinset fun i => cell o (d i) (x i)) : y-x ∈ choices d := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  have h := Fintype.mem_piFinset.mp hy i
  refine mem_filter.mpr ⟨Cumulant.Model.mem_box.mpr fun c => (cell_dist h c).le,fun c => ?_⟩
  have hp := cell_parity h c
  simp only [Pi.sub_apply,Int.even_iff]
  omega

def coefficient (H : Fin r → Site → Site → ℝ) (x z : Fin r → Site) : ℝ :=
  ∏ i, H i (x i) (x i + z i)

theorem Stencil.action (h : Stencil o D d k b H) (x : Fin r → Site) (f : (Fin r → Site) → ℝ) :
    rows (fun _ => o) d H f x = ∑ z ∈ choices d, coefficient H x z * Fine.mixed D f x z := by
  let V := Fintype.piFinset fun i => cell o (d i) (x i)
  have he : V.image (· - x) ⊆ choices d := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact cell_offset hy
  rw [← h.mixed x f,← sum_subset he,sum_image (fun _ _ _ _ hz => sub_left_inj.mp hz)]
  · refine sum_congr rfl fun y _ => ?_
    simp [coefficient]
  intro z _ hz
  have hn : x+z ∉ V := fun hv => hz (mem_image.mpr ⟨x+z,hv,add_sub_cancel_left _ _⟩)
  rw [Fintype.mem_piFinset] at hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  rw [coefficient,prod_eq_zero (mem_univ i) ((h.local_row i).zero hi),zero_mul]

variable {n R : ℕ} {f : (Fin r → Site) → ℝ}

theorem Stencil.estimate (h : Stencil o D d k b H) (p : ℤ) (s : Fin r → Prop) [DecidablePred s]
    {A : ℝ} (ha : 0 ≤ A)
    (he : ∀ z ∈ choices d, Bound (table s (front₀ p 0 R R) (fun x => |Fine.mixed D f x z|)) A) :
    Bound (table s (front₀ p 0 R R) (rows (fun _ => o) d H f))
      ((1 + 27 * max 1 b)^r * A) := by
  let W (z x : Fin r → Site) := coefficient H x z * Fine.mixed D f x z
  have hz (z) (h' : z ∈ choices d) :
      Bound (table s (front₀ p 0 R R) (W z)) (fees d b z * A) := by
    refine dominate_table (he z h') (fees_nonneg _ _ _) fun x _ => ?_
    unfold W
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h.product x z) (abs_nonneg _)
  have eq : rows (fun _ => o) d H f = fun x => ∑ z ∈ choices d, W z x :=
    funext fun x => h.action x f
  rw [eq]
  have ht : Bound (table s (front₀ p 0 R R) (fun x => ∑ z ∈ choices d, W z x))
      (∑ z ∈ choices d, fees d b z * A) := isCross_bound.sum _ hz
  refine ht.mono ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (fees_sum h.side) ha

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
