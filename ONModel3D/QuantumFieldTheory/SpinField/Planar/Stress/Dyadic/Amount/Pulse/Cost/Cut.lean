module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Mask

/-! A single column mask per sensor, shared by every lattice row in its cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open Height.Distance

variable {I : Type} (N : Nets) (r : ℕ) (ω : Nets.Sample)
    (j : I → Nets.Label) (A B : Finset I)

/-- Cells of either grid obey the same diameter allowance. -/
def Fine (d : ℝ) : Prop := ∀ e, N.length e / N.k ≤ d/256

/-- A single near-pin row causes its entire cell to be set aside. -/
def close (S : Finset Site) (d : ℝ) (i : I) : Prop :=
  ∃ x ∈ Cell.sites N r ω (j i), ∃ z ∈ S, ‖x - z‖ ≤ 2*d

open scoped Classical in
def cut (S : Finset Site) (d : ℝ) (i : I) (l : Coordinate N r ω j A B) : Bool :=
  decide (close N r ω j S d i ∨ ∃ y ∈ Cell.sites N r ω (j i),
    ‖y - position N r ω j A B l‖ ≤ d)

def mask (S : Finset Site) (d : ℝ) (k : Coordinate N r ω j A B) :=
  cut N r ω j A B S d (label N r ω j A B k)

variable {N r ω j A B} {d : ℝ} {S : Finset Site} {i : I} {x y : Site}

theorem cut_iff (l : Coordinate N r ω j A B) :
    cut N r ω j A B S d i l = true ↔ close N r ω j S d i ∨
      ∃ y ∈ Cell.sites N r ω (j i), ‖y - position N r ω j A B l‖ ≤ d := by
  simp [cut]

theorem cut_all (A B : Finset I) (h : close N r ω j S d i) :
    cut N r ω j A B S d i = fun _ => true :=
  funext fun l => (cut_iff l).mpr (.inl h)

theorem position_bound {q : Nets.Label} (hx : x ∈ Cell.sites N r ω q) :
    ‖Grid.embed x - N.point ω q‖ ≤ N.length q.1 / N.k := by
  have h := Block.nearestSite_bound N ω q.1 x
  rw [(Cell.mem_sites.mp hx).2, Prod.mk.eta] at h
  exact h

theorem diameter {q : Nets.Label} (hf : Fine N d)
    (hx : x ∈ Cell.sites N r ω q) (hy : y ∈ Cell.sites N r ω q) :
    ‖x - y‖ ≤ d/128 := by
  rw [← Grid.norm_embed, Grid.embed_sub]
  have h := norm_sub_le_norm_sub_add_norm_sub (Grid.embed x) (N.point ω q) (Grid.embed y)
  rw [norm_sub_rev (N.point ω q) (Grid.embed y)] at h
  exact h.trans (by linarith only [hf q.1, position_bound hx, position_bound hy])

theorem mask_near (hf : Fine N d) (hd : 0 ≤ d) (k l : Coordinate N r ω j A B)
    (h : mask N r ω j A B S d k l = true) :
    Near S d (position N r ω j A B k) (position N r ω j A B l) := by
  rcases (cut_iff l).mp h with ⟨x,hx,z,hz,hxz⟩ | ⟨x,hx,hxl⟩
  · refine .inl ⟨z,hz,(norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_⟩
    linarith only [hd,diameter hf (position_mem k) hx,hxz]
  refine .inr ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_)
  linarith only [hd,diameter hf (position_mem k) hx,hxl]

theorem fine_of_width {L : ℕ} {u : ℝ} (hu : 0 < u) (hk : 256/u ≤ N.k)
    (hl : ∀ e, N.length e ≤ Block.width L) : Fine N (u * Block.width L) := by
  intro e
  have h' := (div_le_iff₀ hu).mp hk
  have hp : (0:ℝ) < N.k := Nat.cast_pos.mpr N.k_pos
  rw [div_le_div_iff₀ hp (by norm_num)]
  refine (mul_le_mul_of_nonneg_right (hl e) (by norm_num : (0:ℝ) ≤ 256)).trans ?_
  exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (Block.width L))).trans_eq (by ring)

theorem coordinate_card {D : Finset I} {b : Bool} {L : ℕ} {c v : Site}
    (hp : Block.Panel N r ω b j D c L v) (ha : A ⊆ D) (hb : B ⊆ D) (hab : Disjoint A B) :
    (Fintype.card (Coordinate N r ω j A B) : ℝ) ≤ 16000 * (Block.width L : ℝ)^3 := by
  let V := move (Block.center c L v) (box (7 * Block.width L))
  have h := sum_twice (f := fun _ => (1:ℝ)) (position_inside hp ha hb)
    (twice ha hb hab hp.distinct) (fun _ => zero_le_one)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hc := Overlap.total_bound (Block.width_pos L) (Finset.Subset.refl V)
  exact h.trans ((mul_le_mul_of_nonneg_left hc zero_le_two).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
