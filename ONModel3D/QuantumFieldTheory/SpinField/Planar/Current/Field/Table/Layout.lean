module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Six
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Result

/-! Double centres and their short ordinary dipoles. The ordinary
weight is the same at all centres. A single enlargement of the charge
weight pays for both the one-centre and two-centre estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Decay.Growth (Leg centre near price)
open Charge.Tail (radius)
open PhaseDiagram.Decay.Growth.Leg (fix aux)

abbrev Label (m : ℕ) := Leg (Fin m) Empty

variable {m : ℕ}

def bond (h : ℝ) (p : Label m → Site) (i : Fin m) :=
  twoPoint (state h) (p (aux i) - p (fix i))

structure Layout (h : ℝ) (r : ℕ) (g G B D L : ℝ) (p : Label m → Site) : Prop where
  row : Shell h r g G B
  cost : 0 < D
  scale : g ≤ D^2
  gap : ∀ a b : Label m, a ≠ b → r ≤ radius (p a - p b)
  upper : ∀ a b : Label m, centre a ≠ centre b → twoPoint (state h) (p b - p a) ≤ D^2
  lower : ∀ i j : Fin m, g ≤ twoPoint (state h) (p (fix j) - p (fix i))
  dipole : ∀ i : Fin m, L * D^2 ≤ bond h p i

variable {h g G B D L : ℝ} {r : ℕ} {p : Label m → Site}

theorem Layout.bound (s : Layout h r g G B D L p) (hL : 1 ≤ L) (i : Fin m) :
    D^2 ≤ bond h p i :=
  (le_mul_of_one_le_left (sq_nonneg _) hL).trans (s.dipole i)

theorem Layout.positive (s : Layout h r g G B D L p) (hL : 1 ≤ L) (i : Fin m) :
    0 < bond h p i := (sq_pos_of_pos s.cost).trans_le (s.bound hL i)

theorem Layout.near_cost (s : Layout h r g G B D L p) (hL : 1 ≤ L) (i : Fin m) (a : Label m) :
    D ≤ near (bond h p) (fun _ => D) (fun _ : Empty => 0) i a := by
  cases a with
  | fix _ => exact le_rfl
  | free e => exact e.elim
  | aux k =>
    rw [PhaseDiagram.Decay.Growth.near]
    split
    · exact Real.le_sqrt_of_sq_le (s.bound hL i)
    · exact le_rfl

theorem Layout.triple (s : Layout h r g G B D L p) (hh : 0 < h) (hL : 1 ≤ L)
    {K : ℝ} (hK : 1 ≤ K) (i : Fin m) (a b : Label m) (ha : a ≠ fix i) (hb : b ≠ fix i) :
    balanced h p {fix i,fix i} {a,b} ≤
      K * (factor (G/g) * B) *
        near (bond h p) (fun _ => D) (fun _ : Empty => 0) i a *
        near (bond h p) (fun _ => D) (fun _ : Empty => 0) i b := by
  have hf := zero_lt_one.trans_le (factor_one (div_pos s.row.large s.row.small))
  have hp := mul_pos hf s.row.harmonic
  rw [placed_three,mul_assoc (K * _)]
  refine (three_price hh s.row (s.gap _ _ ha) (s.gap _ _ hb)).trans ?_
  have hg := s.scale
  rw [sq] at hg
  exact mul_le_mul (le_mul_of_one_le_left hp.le hK)
    (hg.trans (mul_le_mul (s.near_cost hL i a) (s.near_cost hL i b) s.cost.le
      (s.cost.le.trans (s.near_cost hL i a)))) s.row.small.le
    (mul_nonneg (zero_le_one.trans hK) hp.le)

theorem Layout.mirror (s : Layout h r g G B D L p) (hh : 0 < h) (hL : 1 ≤ L)
    {K : ℝ} (hK : 1 ≤ K) (i j : Fin m) (hij : i ≠ j) :
    balanced h p {fix i,fix i,aux j} {aux i,fix j,fix j} ≤
      K * (factor (G/g) * B * (factor (G/g) * B) * Real.sqrt (bond h p i * bond h p j)) := by
  have ht := six_price hh s.row (x := p (fix i)) (y := p (fix j)) (u := p (aux j))
    (v := p (aux i)) (s.gap _ _ (by simp [Ne.symm hij])) (s.gap _ _ (by simp [hij]))
    (s.gap _ _ (by simp)) (s.gap _ _ (by simp)) (s.lower i j)
  have hg : g ≤ Real.sqrt (bond h p i * bond h p j) :=
    s.scale.trans (Real.le_sqrt_of_sq_le (by
      rw [sq (D^2)]
      exact mul_le_mul (s.bound hL i) (s.bound hL j)
        (sq_nonneg _) (s.positive hL i).le))
  simp only [balanced,Multiset.insert_eq_cons,Multiset.card_cons,Multiset.card_singleton,
    ite_true,Multiset.map_cons,Multiset.map_singleton]
  rw [← sq]
  exact ht.trans ((mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans
    (le_mul_of_one_le_left (by positivity) hK))

theorem unit_price (D : ℝ) (a : Label m) :
    price (fun _ => D) (fun _ : Empty => 0) a = D := by
  cases a with
  | fix _ => rfl
  | aux _ => rfl
  | free e => exact e.elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
end
