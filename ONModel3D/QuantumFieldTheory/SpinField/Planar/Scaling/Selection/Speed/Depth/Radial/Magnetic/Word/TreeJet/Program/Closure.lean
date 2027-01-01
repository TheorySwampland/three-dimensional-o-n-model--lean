module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The open word is compared once with its measured value. All completed words retain the exact scalar factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Network Network.Diagram
open Forest (children subtree roots)
open Cut (Atom Key Program Scheme)
open scoped Classical Topology

variable {s : Shape} {α β κ : Type} [Fintype κ] {A B : ℝ} {x : Data s}
    {L k j n : ℕ} {H K D M r η ε : ℝ}
    {U : Scheme s α β κ} {P : Program α β}
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready Safe Margin Inside)
open QFTInfra.Foundation (radius)
variable {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {i : Chain (Contact.form t)}
variable {Ω : Type} [Fintype Ω] {Q : Model Ω}
    {f : Atom (Contact.form t) → Ω → Direction} {g : Contact.Slot t → Direction}

structure Closure (Q : Model Ω) (k : ℕ) (r K η ε : ℝ) (j : ℕ) (t : F.Tone)
    (f : Atom (Contact.form t) → Ω → Direction) (g : Contact.Slot t → Direction) : Prop where
  size : 1 ≤ K
  nonneg : 0 ≤ η
  paid : ∀ w, Ready ε t j w → testNorm k r (g (.inl w)) ≤ K^(w.card+1)
  gate : ∀ i, ∀ n < (Contact.form t).2.2 i+1, ∀ a c : κ, testNorm k r (g (.inr (i,n,a,c))) ≤ K
  close : ∀ w, Ready ε t j w →
    testNorm k r (g (.inl w) - Q.law ((w.map f).prod)) ≤ η*K^(w.card+1)

namespace Closure
variable {V : Program (Atom (Contact.form t)) (Key (Contact.form t) κ)}
    {p : Atom (Contact.form t) → Prop}
    (h : Closure Q k r K η ε j t f g) (hs : Space b t L j ε)
    (hp : Magnetic.Word.Geometry.Guard F.ratio.val ε (scene t) V p)
    (hv : V.Budget n D) (hn : n ≤ j)

include h hs hp hv hn

omit [Fintype κ] in
theorem ready (l : V.I) (a) (ha : a ∈ V.factors l) :
    testNorm k r (g a) ≤ K^Cut.length a := by
  have he := hp.factors l a ha
  cases a with
  | inl w =>
    apply h.paid w
    refine hs.ready he (le_trans ?_ ((hv.count l).trans hn))
    rcases Multiset.mem_cons.mp ha with e | e
    · obtain rfl := Sum.inl.inj e
      exact Nat.le_add_right ..
    obtain ⟨z,hz⟩ := Multiset.exists_cons_of_mem e
    rw [Program.size,hz,Multiset.map_cons,Multiset.sum_cons,Cut.length]
    omega
  | inr z =>
    obtain ⟨i,n,a,b⟩ := z
    rw [Cut.length,pow_one]
    exact h.gate _ _ he a b

omit [Fintype κ] in
theorem seal_estimate :
    testNorm k r (V.finish C g) ≤ D*K^(n+1) ∧
      testNorm k r (V.finish C g-Q.law (display f g V)) ≤ η*(D*K^(n+1)) := by
  have hr := h.ready hs hp hv hn
  refine ⟨Program.finish_bound hv (fun a => by simp [testNorm]) h.size hr,?_⟩
  rw [mul_left_comm]
  exact law_change f g Q hv h.size h.nonneg
    (fun l => h.close _ (hs.ready (hp.free l)
      ((Nat.le_add_right ..).trans ((hv.count l).trans hn))))
    (fun l u hu => hr l u (Multiset.mem_cons_of_mem hu))

end Closure

namespace Closure

variable (h : Closure Q k r K η ε j t f g) (hs : Space b t L j ε)
    (hb : (b.scheme (Contact.form t)).Bounded L H)
    (hB : Cut.Wall.fee κ H * K ≤ B)
local notation "P" => partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t)
local notation "m" => spent L F.protect F.ratio.val (scene t)
local notation "S" => (H*K^(L+1))

include h hs hb hB

theorem closed :
    testNorm k r ((Contact.code b t).finish C g - Q.law (display f g (Contact.code b t))) ≤
      η*(K*B^(full L (Contact.form t))) := by
  have ha := hs.location.program b.base hs.valid hs.protect hs.wide b.small
  obtain ⟨_,he⟩ := h.seal_estimate hs ha (full_budget hs.valid hs.outer hs.wide hb) hs.count
  refine he.trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  rw [pow_succ,← mul_assoc,← mul_pow,mul_comm _ K]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (zero_le_one.trans (Cut.Wall.fee_ge ..)) (zero_le_one.trans h.size)) hB _)
    (zero_le_one.trans h.size)

end Closure

namespace Closure

variable (h : Closure Q k r K η ε j t f g) (hs : Space b t L j ε)
    (hb : (b.scheme (Contact.form t)).Bounded L H)
    (hB : Cut.Wall.fee κ H * K ≤ B)
local notation "P" => partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t)
local notation "m" => spent L F.protect F.ratio.val (scene t)
local notation "S" => (H*K^(L+1))

include h hs hb hB

theorem prefix_price (hn : n < (Contact.form t).2.2 i+1) (v : κ) :
    let V := (Contact.wall b t i n).outside v
    testNorm k r ((V.mul (P i n)).finish C g) ≤ S*B^(m i n) ∧
      testNorm k r ((V.mul (P i n)).finish C g -
        Q.law (display f g V * display f g (P i n))) ≤ η*(S*B^(m i n)) := by
  intro V
  have hh := (hb i n hn).outside v
  have ht := hh.mul (partial_budget hs.valid hs.outer hs.wide hb i hn.le)
  have hp := h.seal_estimate hs (hs.row hn v) ht
    ((spent_wall hs.valid hs.outer hs.wide i hn).trans hs.count)
  have hz : 0 ≤ H := (Cut.Program.variation_nonneg V).trans hh.signed
  have hf := zero_le_one.trans (Cut.Wall.fee_ge κ H)
  have hk := zero_le_one.trans h.size
  have he : H * (Cut.Wall.fee κ H)^(m i n) * K^(L + m i n + 1) ≤ S*B^(m i n) := by
    rw [show L + m i n + 1 = L+1+m i n by omega,pow_add]
    refine le_trans (b := S*(Cut.Wall.fee κ H*K)^(m i n)) ?_
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hf hk) hB _) (by positivity))
    rw [mul_pow]
    exact le_of_eq (by ring)
  rw [← display_mul]
  exact ⟨hp.1.trans he,hp.2.trans (mul_le_mul_of_nonneg_left he h.nonneg)⟩

end Closure

namespace Closure

variable (h : Closure Q k r K η ε j t f g) (hs : Space b t L j ε)
    (hb : (b.scheme (Contact.form t)).Bounded L H)
    (hB : Cut.Wall.fee κ H * K ≤ B)
local notation "P" => partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t)
local notation "m" => spent L F.protect F.ratio.val (scene t)
local notation "S" => (H*K^(L+1))

include h hs hb hB

theorem contraction_bound (hn : n < (Contact.form t).2.2 i+1) (v : κ) :
    testNorm k r (contraction g (Contact.wall b t i n) (P i n) v) ≤
      (Fintype.card κ*(K*S))*B^(m i n) := by
  unfold contraction
  refine (map_sum_le_sum ..).trans ?_
  have hp (w : κ) := h.prefix_price hs hb hB hn w
  refine (sum_le_sum fun w _ => (map_mul_le_mul _ _ _).trans
    (mul_le_mul (h.gate i n hn v w) (hp w).1 (apply_nonneg ..)
      (zero_le_one.trans h.size))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

end Closure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
