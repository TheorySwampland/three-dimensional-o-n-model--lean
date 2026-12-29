module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sum

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control

open Reference Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

theorem size_smul (k p : ℕ) (c : ℝ) (x : regular hk) :
    size hk k p (c • x).val = ‖c‖ * size hk k p x.val := by
  have hNorm (y : Hilbert q) : lpNorm (⇑(c • y)) p q.toMeasure =
      ‖c‖ * lpNorm (⇑y) p q.toMeasure := by
    rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul ..),toReal_eLpNorm,lpNorm_const_smul,
      coe_nnNorm]
  unfold size price
  simp_rw [Submodule.coe_smul_of_tower,map_smul,hNorm,mul_left_comm (Orbit.weight _ _) ‖c‖]
  rw [tsum_mul_left]

theorem size_mono {i j p r : ℕ} (hp : 2 ≤ p) (hpr : p ≤ r) (hij : i ≤ j)
    (x : regular hk) : size hk i p x.val ≤ size hk j r x.val := by
  refine hasSum_le ?_ (total hk i p hp x) (total hk j r (hp.trans hpr) x)
  intro n
  apply mul_le_mul _ _ lpNorm_nonneg (zero_le_one.trans (weight_one ..))
  · exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hij
  have h := (slice_moment hk n (regular_moment x r) (by omega)).1
  exact ENNReal.toReal_mono h.ne (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hpr))

theorem size_sub (k : ℕ) {p : ℕ} (hp : 2 ≤ p) (x y : regular hk) :
    size hk k p (x-y).val ≤ size hk k p x.val + size hk k p y.val := by
  refine hasSum_le ?_ (total hk k p hp _) ((total hk k p hp x).add (total hk k p hp y))
  intro j
  simp only [price,Submodule.coe_sub,map_sub,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (weight_one ..))
  have hx := (slice_moment hk j (regular_moment x p) (by omega)).1
  have hy := (slice_moment hk j (regular_moment y p) (by omega)).1
  rw [← toReal_eLpNorm,← toReal_eLpNorm,← toReal_eLpNorm,
    ← ENNReal.toReal_add hx.ne hy.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx.ne,hy.ne⟩)
    (Moment.difference _ _ (by omega))

/-- Control by one spatial weight and one finite moment. -/
def Bound (f : regular hk → ℝ) : Prop :=
  ∃ k p : ℕ, 2 ≤ p ∧ ∃ C ≥ (0:ℝ), ∀ x, f x ≤ C * size hk k p x.val

variable {f g : regular hk → ℝ}

theorem Bound.mono (h : Bound g) (hfg : ∀ x, f x ≤ g x) : Bound f := by
  obtain ⟨k,p,hp,C,hC,h⟩ := h
  exact ⟨k,p,hp,C,hC,fun x => (hfg x).trans (h x)⟩

theorem Bound.smul (h : Bound f) {c : ℝ} (hc : 0 ≤ c) : Bound (fun x => c * f x) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := h
  exact ⟨k,p,hp,c*C,mul_nonneg hc hC,fun x =>
    (mul_le_mul_of_nonneg_left (h x) hc).trans_eq (mul_assoc _ _ _).symm⟩

theorem Bound.add (h : Bound f) (h' : Bound g) : Bound (fun x => f x + g x) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := h
  obtain ⟨j,r,hr,D,hD,h'⟩ := h'
  refine ⟨max k j,max p r,hp.trans (le_max_left _ _),C+D,add_nonneg hC hD,fun x => ?_⟩
  rw [add_mul]
  exact add_le_add
    ((h x).trans (mul_le_mul_of_nonneg_left (size_mono hp (le_max_left _ _) (le_max_left _ _) x) hC))
    ((h' x).trans (mul_le_mul_of_nonneg_left (size_mono hr (le_max_right _ _) (le_max_right _ _) x) hD))

theorem Bound.sum {ι : Type*} {u : ι → regular hk → ℝ} {I : Finset ι}
    (h : ∀ i ∈ I, Bound (u i)) : Bound (fun x => ∑ i ∈ I, u i x) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨0,2,le_rfl,0,le_rfl,fun _ => by simp⟩
  | @insert i I hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem bound_norm : Bound (fun x : regular hk => ‖x.val‖) :=
  ⟨0,2,le_rfl,1,zero_le_one,fun x => (Center.Test.norm_le x).trans_eq (one_mul _).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control
end
