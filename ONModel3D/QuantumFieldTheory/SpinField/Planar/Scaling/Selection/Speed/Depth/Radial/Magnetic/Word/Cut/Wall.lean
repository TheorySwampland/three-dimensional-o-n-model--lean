module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Budget
import Mathlib.Tactic.Ring

/-! At each mark the unchanged term is joined by the negative
contraction with a pair of templates and one inverse Gram entry. The
same expansion can be evaluated in the lattice and in formal series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Finset
open scoped Classical

variable {α β κ : Type} [Fintype κ] {P : Program α β} {L n : ℕ} {H D : ℝ}

structure Wall (α β κ : Type) where
  inside : κ → Program α β
  outside : κ → Program α β
  key : κ → κ → β

def Program.finish {K : Type*} [CommRing K] (c : ℝ →+* K) (g : Slot α β → K)
    (P : Program α β) : K :=
  ∑ i, c (P.weight i) * g (.inl (P.free i)) * ((P.done i).map g).prod

namespace Wall

open Program

def erase (W : Wall α β κ) (P : Program α β) : Program α β :=
  P.sub (combine (fun _ : κ × κ => 1) fun ij =>
    (W.inside ij.1).mul ((gate (W.key ij.1 ij.2)).mul ((W.outside ij.2).mul P).close))

theorem value_erase {K : Type*} [CommRing K] (c : ℝ →+* K) (f : α → K) (g : Slot α β → K)
    (W : Wall α β κ) (P : Program α β) :
    value c f g (W.erase P) = value c f g P -
      ∑ i, value c f g (W.inside i) * ∑ j,
        g (.inr (W.key i j)) * finish c g ((W.outside j).mul P) := by
  simp only [erase,value_sub,value_combine,value_mul,value_gate,value_close,finish,
    map_one,one_mul,Fintype.sum_prod_type,mul_sum]

structure Bounded (W : Wall α β κ) (L : ℕ) (H : ℝ) : Prop where
  inside : ∀ i, (W.inside i).Budget L H
  outside : ∀ i, (W.outside i).Budget L H

def size (L : ℕ) := 2*L+2

def fee (κ : Type) [Fintype κ] (H : ℝ) := 1 + (Fintype.card (κ × κ) : ℝ) * H^2

theorem fee_ge (κ : Type) [Fintype κ] (H : ℝ) : 1 ≤ fee κ H :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem Bounded.erase {W : Wall α β κ} (h : W.Bounded L H) (hp : P.Budget n D) :
    (W.erase P).Budget (n+size L) (D * fee κ H) := by
  let U (ij : κ × κ) := (W.inside ij.1).mul ((gate (W.key ij.1 ij.2)).mul
    ((W.outside ij.2).mul P).close)
  have hu (ij : κ × κ) : (U ij).Budget (L+(1+(L+n+1))) (H*(1*(H*D))) :=
    (h.inside _).mul ((Budget.gate _).mul ((h.outside _).mul hp).close)
  refine (hp.sub (Budget.combine hu (fun _ => 1))).mono ?_ ?_
  · unfold size
    omega
  · simp only [fee,abs_one,sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)

/-- The first n erasures. A packet of one mark is a single erasure. -/
def packet (W : ℕ → Wall α β κ) (P : Program α β) : ℕ → Program α β
  | 0 => P
  | k+1 => (W k).erase (packet W P k)

theorem packet_budget {W : ℕ → Wall α β κ} (m : ℕ) (hp : P.Budget n D)
    (h : ∀ k < m, (W k).Bounded L H) :
    (packet W P m).Budget (n + m*size L) (D * fee κ H ^ m) := by
  induction m with
  | zero => simpa only [packet,zero_mul,add_zero,pow_zero,mul_one] using hp
  | succ m ih =>
    rw [packet,Nat.succ_mul,← add_assoc,pow_succ,← mul_assoc D]
    exact (h m (Nat.lt_succ_self _)).erase (ih fun k hk => h k (Nat.lt_succ_of_lt hk))

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
