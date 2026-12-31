module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Insert.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Insert.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Orbit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Orbit
import Mathlib.Tactic.Positivity

/-! Start the background evolution at angle zero. Observations
already passed are acted on by the perturbed orbit. Later ones
remain in the unperturbed product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert

open Complex Set Perturb UniqueCFT.Modular
open Dyson (Valid Word Evolution)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type} {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {A W : ℂ → H →L[ℂ] H} {V : ι → ℂ → H →L[ℂ] H} {i : ι}

def turn (V : ι → ℂ → H →L[ℂ] H) (A W : ℂ → H →L[ℂ] H) (j : ι) (z : ℂ) :=
  A z * V j z * W z

def start (V : ι → ℂ → H →L[ℂ] H) (Ω : H) (i : ι) (l : List (ℝ × ι)) (k : Word) :=
  orbitWord V Ω (combine i l k)

def path (V : ι → ℂ → H →L[ℂ] H) (Ω : H) (i : ι) (A W : ℂ → H →L[ℂ] H)
    (l : List (ℝ × ι)) (r : ℝ) (k : Word) : H :=
  match l with
  | [] => A (r*I) (start V Ω i [] k)
  | p :: m => if p.1 ≤ r then turn V A W p.2 (p.1*I) (path V Ω i A W m r k)
    else A (r*I) (start V Ω i (p::m) k)

variable {l : List (ℝ × ι)} {k : Word} {r : ℝ}

omit [CompleteSpace H] in
theorem cons (V : ι → ℂ → H →L[ℂ] H) (Ω : H) (p : ℝ × ι) (l : List (ℝ × ι)) :
    orbitWord V Ω (p::l) = V p.2 (p.1*I) (orbitWord V Ω l) := by
  simp only [orbitWord,orbitProduct,List.map_cons,List.prod_cons,zero_add,mul_apply_eq_comp]

omit [CompleteSpace H] in
theorem finish (V : ι → ℂ → H →L[ℂ] H) (Ω : H) (i : ι) (A W : ℂ → H →L[ℂ] H)
    (hl : Ordered l) :
    path V Ω i A W l Real.pi [] =
      orbitWord (turn V A W) (A (Real.pi*I) Ω) l := by
  induction l with
  | nil =>
    rw [path,start,combine_nil]
    simp [orbitWord,orbitProduct]
  | cons p l ih =>
    rw [path,ite_eq_left (hl.1 p (List.mem_cons_self ..)).2,cons,ih
      ⟨fun q hq => hl.1 q (List.mem_cons_of_mem _ hq),(List.pairwise_cons.mp hl.2).2⟩]

variable (T : Twist h h' (fun z => -V i z) A W)

include T

theorem early (hk : Valid r k) (hl : ∀ p ∈ l, r ≤ p.1) :
    path V Ω i A W l r k = A (r*I) (start V Ω i l k) := by
  induction l with
  | nil => rw [path]
  | cons p l ih =>
    rw [path]
    split
    · next hp =>
      have he := le_antisymm hp (hl p (List.mem_cons_self ..))
      have hc : combine i (p::l) k = p :: combine i l k :=
        combine_left i (show Valid p.1 k by rwa [he])
      rw [ih (fun q hq => hl _ (List.mem_cons_of_mem _ hq)),start,start,hc,cons,turn,he,
        mul_apply_eq_comp,← mul_apply_eq_comp (W _) (A _),T.left,one_apply_eq_self,mul_apply_eq_comp]
    rfl

theorem leading (hV : ∀ j, Orbit h h' (V j)) (hk : Valid r k) (hl : ∀ p ∈ l, r ≤ p.1) :
    Step (start V Ω i l) (path V Ω i A W l) r k := by
  have hi : Continuous (fun t : ℝ => (t:ℂ)*I) := continuous_ofReal.mul continuous_const
  have hA : Continuous (fun t : ℝ => A (t*I)) := T.entire.continuous.comp hi
  have hv : Continuous (fun t : ℝ => V i (t*I)) := (hV i).entire.continuous.comp hi
  refine Step.integrate hk.radius.1 (Dyson.imaginary_deriv T (start V Ω i l k))
    (hA.clm_apply (hv.clm_apply continuous_const)) ?_ (early T hk hl).symm ?_
  · rw [ofReal_zero,zero_mul,T.zero,one_apply_eq_self]
  intro t ht
  have ha := fun p hp => ht.2.trans_le (hl p hp)
  rw [early T (hk.cons ht) (fun p hp => (ha p hp).le),start,start,combine_right i ha,cons]

theorem step (hV : ∀ j, Orbit h h' (V j)) (hl : Ordered l) (hk : Valid r k) :
    Step (start V Ω i l) (path V Ω i A W l) r k := by
  induction l generalizing r with
  | nil => exact leading T hV hk (by simp)
  | cons p l ih =>
    have ha := hl.1 p (List.mem_cons_self ..)
    obtain ⟨hb,hc⟩ := List.pairwise_cons.mp hl.2
    have hm : Ordered l := ⟨fun q hq => hl.1 q (List.mem_cons_of_mem _ hq),hc⟩
    have hs : ∀ q ∈ p::l, p.1 ≤ q.1 := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact le_rfl
      exact hb _ h
    rcases le_total r p.1 with h₁|h₁
    · exact leading T hV hk (fun q hq => h₁.trans (hs q hq))
    have hk' := before hk ⟨ha.1,h₁⟩
    refine Step.cross ⟨ha.1,h₁⟩ (leading T hV hk' hs) (ih hm hk') (ih hm hk)
      (turn V A W p.2 (p.1*I)) ?_ ?_ ?_
    · rw [path,ite_eq_left le_rfl]
    · rw [path,ite_eq_left h₁]
    intro t ht
    rw [path,ite_eq_left ht.1.le]

variable {c : ι → ℝ}

omit T in
theorem light (hc : ∀ j, 0 ≤ c j) (hl : ∀ p ∈ l, c p.2 ≤ 1) : Level.cost c l ≤ 1 := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    change c p.2 * Level.cost c l ≤ 1
    exact (mul_le_of_le_one_left (cost_nonneg hc l) (hl _ (List.mem_cons_self ..))).trans
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

theorem evolution (hV : ∀ j, Orbit h h' (V j)) (hb : ∀ j, ‖V j 0‖ ≤ c j)
    (hΩ : ‖Ω‖ ≤ 1) (hl : Ordered l) (hs : ∀ p ∈ l, c p.2 ≤ 1) :
    Evolution (c i) (start V Ω i l) (path V Ω i A W l) := by
  have hc (j) := (norm_nonneg _).trans (hb j)
  have hn {l : List (ℝ × ι)} {k : Word} (hl : Ordered l) (hs : ∀ p ∈ l, c p.2 ≤ 1)
      (hk : Ordered k) : ‖start V Ω i l k‖ ≤ Dyson.price (c i) k := by
    refine ((orbitWords hV hb).norm_le hΩ _ _ rfl (ordered i hl hk)).trans ?_
    rw [charge]
    exact mul_le_of_le_one_left (Dyson.price_nonneg (hc i) _) (light hc hs)
  refine ⟨hc i,fun _ => hn hl hs,fun {_ _} hk => (step T hV hl hk).1,
    fun {_ _} hk => (step T hV hl hk).2,?_⟩
  have hA : Continuous (fun t : ℝ => A (t*I)) :=
    T.entire.continuous.comp (continuous_ofReal.mul continuous_const)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).exists_bound_of_continuousOn
    hA.continuousOn
  have h₀ := (norm_nonneg _).trans (hB 0 ⟨le_rfl,Real.pi_pos.le⟩)
  have ha {l : List (ℝ × ι)} (hl : Ordered l) (hs : ∀ p ∈ l, c p.2 ≤ 1)
      {r k} (hk : Valid r k) :
      ‖A (r*I) (start V Ω i l k)‖ ≤ B * Dyson.weight (c i) r k :=
    ((A _).le_of_opNorm_le (hB r hk.radius) _).trans (mul_le_mul_of_nonneg_left
      ((hn hl hs hk.order).trans (Dyson.price_le_weight (hc i) hk.radius.1 _)) h₀)
  induction l with
  | nil => exact ⟨B,h₀,fun {_ _} hk => by rw [path]; exact ha hl hs hk⟩
  | cons p l ih =>
    have hm : Ordered l := ⟨fun q hq => hl.1 q (List.mem_cons_of_mem _ hq),
      (List.pairwise_cons.mp hl.2).2⟩
    obtain ⟨b,hb',h⟩ := ih hm (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    let D := turn V A W p.2 (p.1*I)
    refine ⟨max B (‖D‖*b),h₀.trans (le_max_left _ _),fun {r k} hk => ?_⟩
    have hw := Dyson.weight_nonneg (hc i) r k
    rw [path]
    split
    · refine (D.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (h hk) (norm_nonneg D)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hw
    exact (ha hl hs hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert
end
