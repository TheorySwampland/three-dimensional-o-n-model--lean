module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Reading

/-! Insert a neutral word into the full family of single dipoles.
The square estimate has the exact powers of the magnetic unit on
both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Critical Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open Stress Stress.Fixed
open Detect (Row)
open Heat (cosine)
open Heat.Angle (placement)
open scoped BigOperators

variable {β N M g : ℝ} {r R k : ℕ} {ν : Collision.State} {p x q : Charge Site}

def value (ν : Collision.State) (p : Charge Site) (N : ℝ) (q : Charge Site) : ℝ :=
  outer ν p (cosine q) / N

def discrepancy (μ l : Charge Site → ℝ) (g : ℝ) (k : ℕ) (q x : Charge Site) : ℝ :=
  normalized μ g 1 x * both (normalized l g (k+1)) x q -
    both (normalized μ g (k+1)) x q * normalized l g 1 x

def toll (z : Charge Site → ℝ) (g : ℝ) (k : ℕ) (q : Charge Site) (i j : Ends r) : ℝ :=
  debit z g k q (atom Subtype.val i / atom Subtype.val j) +
    debit z g k q (atom Subtype.val i * atom Subtype.val j)

theorem toll_nonneg (z : Charge Site → ℝ) (g : ℝ) (k : ℕ) (q : Charge Site) (i j : Ends r) :
    0 ≤ toll z g k q i j := add_nonneg (debit_nonneg ..) (debit_nonneg ..)

structure Control (β : ℝ) (ν : Collision.State) (p : Charge Site) (r R : ℕ) (N g : ℝ) : Prop where
  row : Row β ν
  pos : 0 < readCharge ν p
  fits : 2*r+1 ≤ R
  norm : 0 < N
  unit : 0 < g
  reader : Reader β R (outer ν p)
  bound : Bounded β (outer ν p) R N

theorem Control.nonneg (h : Control β ν p r R N g) (k : ℕ) (q : Charge Site) :
    0 ≤ normalized (value ν p N) g k q :=
  div_nonneg (div_nonneg (outer_nonneg h.row h.pos _) h.norm.le) (pow_nonneg h.unit.le _)

theorem Control.placement_eq (h : Control β ν p r R N g) (k : ℕ) (q x : Charge Site) :
    placement (readCharge ν) p q 0 x x = N * g^(k+2) *
      discrepancy (readCharge ν) (value ν p N) g k q x := by
  have hN := h.norm
  have hg := h.unit
  rw [outer_placement]
  simp only [sub_zero]
  rw [h.reader.cosines,(expect_reader h.row R).cosines]
  simp only [discrepancy,both,normalized,value,read_cosine,pow_add,pow_one]
  field_simp

private theorem sized_of_toll {l : Observable → ℝ} (hl : Reader β R l) (hg : 0 < g)
    (hM : 0 ≤ M) (h : ∀ n y, Rep r n y → |l (cosine y)| ≤ M * cap β R y) (hq : Rep r k q)
    (i j : Ends r) (hx : x = atom Subtype.val i / atom Subtype.val j ∨
      x = atom Subtype.val i * atom Subtype.val j) :
    Sized l q 0 (M * (g^2 * Real.sqrt (toll (cap β R) g k q i j))) (g^k) x := by
  have he : ∃ d : Ends r, x = atom Subtype.val i * atom Subtype.val d := by
    rcases hx with h₁|h₂
    · exact ⟨j.swap,by rw [h₁,atom_inv,div_eq_mul_inv]⟩
    exact ⟨j,h₂⟩
  have ht : debit (cap β R) g k q x ≤ toll (cap β R) g k q i j := by
    rcases hx with rfl|rfl
    · exact le_add_of_nonneg_right (debit_nonneg ..)
    exact le_add_of_nonneg_left (debit_nonneg ..)
  obtain ⟨d,rfl⟩ := he
  refine sized_of_debit hl hg hM h ((rep_atom d).push i) ?_ ?_ ht
  · rw [mul_assoc]
    exact (hq.push d).push i
  rw [div_eq_mul_inv,mul_assoc]
  exact (hq.inv.push d).push i

theorem Control.determinant (h : Control β ν p r R N g) (hq : Rep r k q) :
    (𝔼 i : Ends r, |discrepancy (readCharge ν) (value ν p N) g k q (atom Subtype.val i)|)^2 ≤
      2 * normalized (value ν p N) g k q *
        (𝔼 i : Ends r, 𝔼 j : Ends r, toll (cap β R) g k q i j) := by
  let D := discrepancy (readCharge ν) (value ν p N) g k q
  let T := fun i j : Ends r => toll (cap β R) g k q i j
  let P := fun i j => g^2 * Real.sqrt (T i j)
  let s := fun i : Ends r => atom Subtype.val i
  have hh := placement_sum (s := s) (P := P) (r := q) (b := 0) (h := g^k) (N := N)
    h.row h.pos (fun i j => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (fun i j _ hx => by
      exact one_mul (P i j) ▸ sized_of_toll (expect_reader h.row R) h.unit zero_le_one
        (fun _ _ hy => hy.row h.row h.fits) hq i j hx)
    (fun i j _ hx => sized_of_toll h.reader h.unit h.norm.le
      (fun _ _ hy => hy.outer h.row h.fits h.norm.le h.bound) hq i j hx)
  let c := (Fintype.card (Ends r):ℝ)
  let _ : Nonempty (Point r) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hN := h.norm
  have hg := h.unit
  have h₁ : (∑ i, |placement (readCharge ν) p q 0 (s i) (s i)|) =
      N * g^(k+2) * c * (𝔼 i, |D (s i)|) := by
    rw [mul_assoc _ c,Fintype.card_mul_expect,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h.placement_eq k,abs_mul,abs_of_pos (mul_pos hN (pow_pos hg _))]
  have h₂ : (∑ i, ∑ j, P i j ^ 2) = (g^2)^2 * (c * (c * (𝔼 i, 𝔼 j, T i j))) := by
    rw [Fintype.card_mul_expect,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.card_mul_expect,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show P i j = g^2 * Real.sqrt (T i j) from rfl,mul_pow,
      Real.sq_sqrt (toll_nonneg ..)]
  rw [h₁,h₂,mul_pow] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos (mul_pos hN (pow_pos hg (k+2))) hc))
  refine hh.trans_eq ?_
  change 2 * outer ν p (cosine q) * (g^k * N * ((g^2)^2 * (c * (c * (𝔼 i, 𝔼 j, T i j))))) =
    _ * (2 * (outer ν p (cosine q) / N / g^k) * (𝔼 i, 𝔼 j, T i j))
  rw [pow_add]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
end
