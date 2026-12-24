module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Closed
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A periodic cross-section contains disjoint copies of a free section.
Removing the edges between the copies compares their cyclic traces,
center-plane/tilt-cost.md, lines 55–60 and 84–88 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {B E C : Type} [Fintype B] [Fintype E] [Fintype C]


/-- The transverse part of a positive lattice step. -/
def shift (M : ℕ) (d : Fin 3) : ZMod M × ZMod M :=
  (((Pi.single d 1 : Site) 1 : ℤ), ((Pi.single d 1 : Site) 2 : ℤ))

/-- Disjoint copies of a section in the periodic square of side `M`. -/
structure Tiling (u v : E → B) (C : Type) (M : ℕ) where
  site : C × B ≃ ZMod M × ZMod M
  dir : E → Fin 3
  dir_ne : ∀ e, dir e ≠ 0
  next : ∀ c e, site (c, v e) = site (c, u e) + shift M (dir e)
  inj : Function.Injective fun e => (u e, dir e)

theorem exchange_torus {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T) :
    exchange (N := N) Prod.fst (target p) (fun _ => β) = action β p := by
  funext σ
  simp only [exchange, action, torusEnergy, target, Fintype.sum_prod_type, Finset.mul_sum]

variable {u v : E → B} {M : ℕ}

namespace Tiling

variable (S : Tiling u v C M) (n : ℕ)

def vertex : C × (Fin (n + 1) × B) ≃ ZMod (n + 1) × ZMod M × ZMod M where
  toFun x := (x.2.1, S.site (x.1, x.2.2))
  invFun y := ((S.site.symm y.2).1, (y.1, (S.site.symm y.2).2))
  left_inv x := by simp
  right_inv y := by simp

def link : C × ((Fin (n + 1) × E) ⊕ (Fin (n + 1) × B)) → (ZMod (n + 1) × ZMod M × ZMod M) × Fin 3
  | (c, .inl e) => ((e.1, S.site (c, u e.2)), S.dir e.2)
  | (c, .inr e) => ((e.1, S.site (c, e.2)), 0)

omit [Fintype B] [Fintype E] [Fintype C] in
theorem link_injective : Function.Injective (S.link n) := by
  rintro ⟨c, e | e⟩ ⟨d, f | f⟩ h
  · have h1 : e.1 = f.1 := congrArg (fun z => z.1.1) h
    have h2 : S.site (c, u e.2) = S.site (d, u f.2) := congrArg (fun z => z.1.2) h
    have h3 : S.dir e.2 = S.dir f.2 := congrArg Prod.snd h
    have h4 := S.site.injective h2
    have h5 := S.inj (Prod.ext (congrArg Prod.snd h4) h3)
    rw [show c = d from congrArg Prod.fst h4, show e = f from Prod.ext h1 h5]
  · exact absurd (congrArg Prod.snd h) (S.dir_ne _)
  · exact absurd (congrArg Prod.snd h).symm (S.dir_ne _)
  · have h1 : e.1 = f.1 := congrArg (fun z => z.1.1) h
    have h2 : S.site (c, e.2) = S.site (d, f.2) := congrArg (fun z => z.1.2) h
    have h4 := S.site.injective h2
    rw [show c = d from congrArg Prod.fst h4, show e = f from Prod.ext h1 (Prod.mk.inj h4).2]

omit [Fintype B] [Fintype E] [Fintype C] in
theorem link_first (x : C × ((Fin (n + 1) × E) ⊕ (Fin (n + 1) × B))) :
    (S.link n x).1 = S.vertex n (x.1, first u n x.2) := by
  rcases x with ⟨c, e | e⟩ <;> rfl

omit [Fintype B] [Fintype E] [Fintype C] in
theorem link_second (x : C × ((Fin (n + 1) × E) ⊕ (Fin (n + 1) × B))) :
    target (prismMap (n + 1) M) (S.link n x) = S.vertex n (x.1, second v n x.2) := by
  rcases x with ⟨c, e | e⟩
  · have hy (y : ZMod (n + 1)) :
        y + (((Pi.single (S.dir e.2) 1 : Site) 0 : ℤ) : ZMod (n + 1)) = y := by
      rw [show (Pi.single (S.dir e.2) 1 : Site) 0 = 0 from
        Pi.single_eq_of_ne (S.dir_ne e.2).symm 1, Int.cast_zero, add_zero]
    exact Prod.ext (hy e.1) (S.next c e.2).symm
  · have hy (y : ZMod (n + 1)) :
        y + (((Pi.single 0 1 : Site) 0 : ℤ) : ZMod (n + 1)) = y + 1 := by
      rw [show (Pi.single 0 1 : Site) 0 = 1 from Pi.single_eq_same 0 1, Int.cast_one]
    have hz : S.site (c, e.2) + shift M 0 = S.site (c, e.2) := by
      simp [shift]
    exact Prod.ext (hy e.1) hz

variable [NeZero M]

include S

omit [Fintype E] in
theorem card_eq : Fintype.card C * Fintype.card B = M^2 := by
  have h := Fintype.card_congr S.site
  simpa only [Fintype.card_prod, ZMod.card, ← sq] using h

variable (β a : ℝ)

theorem twisted_le (h : i ≠ j) (hβ : 0 ≤ β) :
    twisted (N := N) i j (first u n) (second v n) (fun _ => β) (longitudinal a) ^ Fintype.card C ≤
      twisted (N := N) i j Prod.fst (target (prismMap (n + 1) M)) (fun _ => β)
        (fun e => a * uniform e) := by
  rw [← twisted_copy (C := C) h (first u n) (second v n) (fun _ => hβ) (longitudinal a)]
  refine Cylinder.twisted_le h (fun _ => hβ) (fun _ => hβ) (S.vertex n) (S.link n)
    (S.link_injective n) (S.link_first n) (S.link_second n) (fun _ => rfl) ?_
  rintro ⟨c, e | e⟩
  · change a * uniform (_, S.dir e.2) = 0
    simp only [uniform, S.dir_ne, ite_false, mul_zero]
  · change a * uniform (_, (0 : Fin 3)) = a
    simp only [uniform, ite_true, mul_one]

theorem partition_le (hβ : 0 ≤ β) :
    partition (exchange (N := N) Prod.fst (target (prismMap (n + 1) M)) fun _ => β) ≤
      Real.exp (β * ((n + 1) * (2 * M^2 - Fintype.card C * Fintype.card E))) *
        partition (exchange (N := N) (first u n) (second v n) fun _ => β) ^ Fintype.card C := by
  let i : Fin N := ⟨0, N.pos⟩
  have hc : partition (exchange (N := N) (fun e : C × _ => (e.1, first u n e.2))
      (fun e : C × _ => (e.1, second v n e.2)) fun _ => β) =
      partition (exchange (N := N) (first u n) (second v n) fun _ => β) ^ Fintype.card C := by
    have h1 := integral_copy (N := N) (i := i) (j := i) (C := C) (first u n) (second v n)
      (fun _ => β) fun _ => 0
    simp only [total_zero, ← Complex.ofReal_exp] at h1
    rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_pow] at h1
    exact_mod_cast h1
  rw [← hc]
  refine Cylinder.partition_le (fun _ => hβ) (S.vertex n) (S.link n)
    (S.link_injective n) (S.link_first n) (S.link_second n) (fun _ => rfl) (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin, ZMod.card]
  have hq : (Fintype.card C : ℝ) * Fintype.card B = M^2 := by exact_mod_cast S.card_eq
  push_cast
  linear_combination (-(β * (n + 1))) * hq

/-- The cyclic trace of a free section is bounded by the pressure increase on
the periodic cross-section, with an error proportional to the cut edges. -/
theorem trace_le [Nonempty C] (h : i ≠ j) (hβ : 0 ≤ β) (ha : a ≠ 0) (J : ℕ) {g : ℝ}
    (hg : prismGain β i j (2 * J + 1 + 1) M a ≤ g) :
    square (prior B N) (power (prior B N) (rotated i j u v β a) J) ≤
      Real.exp ((2 * J + 2) * (Fintype.card B * (a^2 / 2 * g) +
        β * (2 * Fintype.card B - Fintype.card E))) *
          square (prior B N) (power (prior B N) (step u v β) J) := by
  let n := 2 * J + 1
  let T := twisted (N := N) i j (first u n) (second v n) (fun _ => β) (longitudinal a)
  let Z := partition (exchange (N := N) (first u n) (second v n) fun _ => β)
  let T' := twisted (N := N) i j Prod.fst (target (prismMap (n + 1) M)) (fun _ => β)
    (fun e => a * uniform e)
  let Z' := partition (exchange (N := N) Prod.fst (target (prismMap (n + 1) M)) fun _ => β)
  have hT : 0 < T := twisted_pos h _ _ (fun _ => hβ) _
  have hT' : 0 < T' := twisted_pos h _ _ (fun _ => hβ) _
  have hZ : 0 < Z := LeeYang.partition_pos (LayerBridge.Capacity.continuous_exchange _ _ _ N)
  have hZ' : 0 < Z' := LeeYang.partition_pos (LayerBridge.Capacity.continuous_exchange _ _ _ N)
  let q := Fintype.card C
  have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := C)
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hcard : (q : ℝ) * Fintype.card B = M^2 := by exact_mod_cast S.card_eq
  have h1 : (q : ℝ) * Real.log T ≤ Real.log T' := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hT _) (S.twisted_le n β a h hβ)
  have h2 : Real.log Z' ≤ β * ((n + 1) * (2 * M^2 - q * Fintype.card E)) + q * Real.log Z := by
    have h3 := Real.log_le_log hZ' (S.partition_le n β hβ)
    rwa [Real.log_mul (Real.exp_pos _).ne' (pow_pos hZ _).ne', Real.log_exp, Real.log_pow] at h3
  have h4 : Real.log T' - Real.log Z' ≤ a^2 / 2 * g * ((n + 1) * M^2) := by
    have h5 : torusGain β (prismMap (n + 1) M) i j (fun e => a * uniform e) =
        Real.log T' - Real.log Z' := by
      unfold torusGain gain
      rw [← exchange_torus, ratio_eq, Real.log_div hT'.ne' hZ'.ne']
    have h6 : 0 < a^2 * (((n + 1 : ℕ) : ℝ) * M^2) := by positivity
    have h7 := (div_le_iff₀ h6).mp hg
    rw [h5] at h7
    push_cast at h7
    linarith only [h7]
  have h8 : Real.log T - Real.log Z ≤ (n + 1) * (Fintype.card B * (a^2 / 2 * g) +
      β * (2 * Fintype.card B - Fintype.card E)) := by
    refine le_of_mul_le_mul_left ?_ hq
    rw [← hcard] at h2 h4
    linarith only [h1, h2, h4]
  have h9 : ((n : ℕ) : ℝ) + 1 = 2 * J + 2 := by
    unfold n
    push_cast
    ring
  rw [← twisted_closed, ← partition_closed]
  change T ≤ _ * Z
  rw [← h9, ← div_le_iff₀ hZ, ← Real.log_le_iff_le_exp (div_pos hT hZ),
    Real.log_div hT.ne' hZ.ne']
  exact h8

end Tiling

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
