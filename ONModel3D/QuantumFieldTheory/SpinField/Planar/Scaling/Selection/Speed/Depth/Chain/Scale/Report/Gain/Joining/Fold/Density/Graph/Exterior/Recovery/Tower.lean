module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Stability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Interpolate both directions after measuring the finite system. The positive degrees preserve the projected lower orders and the stable constant term controls every interpolation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Meet Network Resolve
open Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w γ : ℕ → ℝ} {n : ℕ} {m j : ℤ}
    {f g : ℕ → Observation X D E}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

section

def Polynomial (n : ℕ) (f : Observation X D E) : Prop :=
  ∀ t, ∃ A : Coeff X (D →L[ℝ] E) n, ∀ x y, A (fun _ => x) y = f x y t

theorem Polynomial.fixed (p : Probe X D n) {a : Observation X D E} (h : Polynomial n a) :
    p.project a = a := by
  funext x y t
  obtain ⟨A,hA⟩ := h t
  rw [Probe.project,show (fun z b => a z b t) = fun z b => A (fun _ => z) b
    from funext fun z => funext fun b => (hA z b).symm,p.exact_diagonal,hA]

theorem Probe.project_sub (p : Probe X D n) (a b : Observation X D E) :
    p.project (a-b) = p.project a - p.project b := by
  funext x y t
  exact p.evaluate_sub (fun z d => a z d t) (fun z d => b z d t) x y

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem Negligible.sub (hf : Negligible l w γ f) (hg : Negligible l w γ g)
    (hγ : ∀ i, 0 < γ i) : Negligible l w γ (f-g) :=
  fun n => (hf n).sub (hg n) hγ

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem Negligible.add (hf : Negligible l w γ f) (hg : Negligible l w γ g)
    (hγ : ∀ i, 0 < γ i) : Negligible l w γ (f+g) :=
  fun n => (hf n).add (hg n) hγ

theorem Stable.recover {A : ℕ → Operator E}
    (h : Stable l w γ A) (hw : PositiveScale l w) (hγ : ∀ i, 0 < γ i)
    (p : Probe X D n) (hf : Order l w γ (-1) f) (hg : Order l w γ 0 g)
    (he : Negligible l w γ (act A f - g)) (hp : ∀ᶠ s in l, Polynomial n (g s)) :
    Order l w γ 0 f ∧ Negligible l w γ ((fun s => p.project (f s)) - f) := by
  have ha : Order l w γ 0 (act A f) := by
    simpa only [sub_add_cancel] using (he 0).add hg hγ
  have hb := h.bounded hw hf ha
  refine ⟨hb,h.negligible hw ((hb.projection hγ p).sub hb hγ) ?_⟩
  intro m
  refine (((he m).projection hγ p).sub (he m) hγ).replace ?_
  have h₀ : act A ((fun s => p.project (f s)) - f) =
      (fun s => p.project (act A f s)) - act A f := by
    rw [← act_project]
    funext s x y
    exact map_sub (A s) _ _
  rw [h₀]
  filter_upwards [hp] with s hs
  simp only [Pi.sub_apply,p.project_sub,hs.fixed p]
  abel

end

section

abbrev Row (X E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℕ → X → Operator E

abbrev Signal (X D E : Type) := ℕ → Observation X D E

def move (K : Row X E) (f : Signal X D E) : Signal X D E :=
  fun s x y => K s x (f s x y)

def Pays (l : Filter ℕ) (γ : ℕ → ℝ) (K : Row X E) : Prop :=
  ∀ i, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ (u : ℤ → E) (B : ℝ),
    Rated (γ (i+1)) u B → Rated (γ i) (K s x u) (C*B)

def Graded (l : Filter ℕ) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (n : ℕ) (K : Row X E) : Prop :=
  ∀ m : ℕ, ∀ᶠ s in l, ∀ a : Observation X D E, Polynomial m a →
    Polynomial (n+m) (fun x y => K s x (a x y))

omit [NormedSpace ℝ X] [NormedSpace ℝ D] in
theorem Pays.preserve {K : Row X E} (h : Pays l γ K) (hf : Order l w γ m f) :
    Order l w γ m (move K f) := by
  intro i
  obtain ⟨a,ha,h₁⟩ := h i
  obtain ⟨b,hb,h₂⟩ := hf (i+1)
  refine ⟨a*b,mul_nonneg ha hb,?_⟩
  filter_upwards [h₁,h₂] with s hs ht
  rw [mul_assoc]
  exact fun x hx y hy => hs x hx _ _ (ht x hx y hy)

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem Order.sum {ι : Type} (I : Finset ι) {p : ι → Signal X D E}
    (hγ : ∀ i, 0 < γ i) (h : ∀ i ∈ I, Order l w γ m (p i)) :
    Order l w γ m (∑ i ∈ I, p i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Order.zero m
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha)) hγ

theorem Polynomial.sum {ι : Type} (I : Finset ι) {p : ι → Observation X D E}
    (h : ∀ i ∈ I, Polynomial n (p i)) : Polynomial n (∑ i ∈ I, p i) := by
  intro t
  choose! A ha using fun i hi => h i hi t
  refine ⟨∑ i ∈ I, A i,fun x y => ?_⟩
  simp only [_root_.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => ha i hi x y

theorem Polynomial.sub {a b : Observation X D E} (ha : Polynomial n a)
    (hb : Polynomial n b) : Polynomial n (a-b) := by
  intro t
  obtain ⟨A,hA⟩ := ha t
  obtain ⟨B,hB⟩ := hb t
  exact ⟨A-B,fun x y => by rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,← hA,← hB]; rfl⟩

def lower (K : ℕ → Row X E) (u : ℕ → Signal X D E) (n : ℕ) : Signal X D E :=
  ∑ i ∈ Finset.range n, move (K (i+1)) (u (n-(i+1)))

theorem lower_graded {K : ℕ → Row X E} (hK : ∀ i, Graded l D (i+1) (K (i+1)))
    {u : ℕ → Signal X D E} (hu : ∀ i < n, ∀ᶠ s in l, Polynomial i (u i s)) :
    ∀ᶠ s in l, Polynomial n (lower K u n s) := by
  have h (i : ℕ) (hi : i ∈ Finset.range n) :
      ∀ᶠ s in l, Polynomial n (move (K (i+1)) (u (n-(i+1))) s) := by
    have hi' := Finset.mem_range.mp hi
    filter_upwards [hK i (n-(i+1)),hu (n-(i+1)) (by omega)] with s hs ht
    have hp := hs _ ht
    rw [Nat.add_sub_of_le hi'] at hp
    exact hp
  filter_upwards [(eventually_all_finset _).mpr h] with s hs
  rw [lower,Finset.sum_apply]
  exact Polynomial.sum _ hs

end

section

variable {H : ℕ → Operator E} {K : ℕ → Row X E}
    {p : ∀ n, Probe X D n} {u J : ℕ → Signal X D E}

def chosen (p : ∀ n, Probe X D n) (u : ℕ → Signal X D E) (n : ℕ) : Signal X D E :=
  fun s => (p n).project (u n s)

theorem projected (p : Probe X D n) (a : Observation X D E) :
    Polynomial n (p.project a) := by
  intro t
  exact ⟨p.rebuild (fun x y => a x y t),fun _ _ => rfl⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ D] in
theorem lower_order (hγ : ∀ i, 0 < γ i) (hK : ∀ i, Pays l γ (K (i+1)))
    (h : ∀ j < n, Order l w γ m (u j)) : Order l w γ m (lower K u n) := by
  refine Order.sum _ hγ fun i hi => (hK i).preserve (h _ ?_)
  have := Finset.mem_range.mp hi
  omega

omit [NormedSpace ℝ X] [NormedSpace ℝ D] in
theorem lower_error {z : ℕ → Signal X D E} (hγ : ∀ i, 0 < γ i)
    (hK : ∀ i, Pays l γ (K (i+1)))
    (h : ∀ j < n, Negligible l w γ (z j-u j)) :
    Negligible l w γ (lower K z n - lower K u n) := by
  have he : lower K z n - lower K u n = lower K (fun j => z j-u j) n := by
    rw [lower,lower,lower,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext s x y
    exact (map_sub (K (i+1) s x) _ _).symm
  rw [he]
  exact fun m => lower_order hγ hK fun j hj => h j hj m

theorem tower (hw : PositiveScale l w) (hγ : ∀ i, 0 < γ i)
    (hH : Stable l w γ H) (hK : ∀ i, Pays l γ (K (i+1)))
    (hG : ∀ i, Graded l D (i+1) (K (i+1)))
    (hJ : ∀ n, Order l w γ 0 (J n)) (hj : ∀ n, ∀ᶠ s in l, Polynomial n (J n s))
    (hu : ∀ n, Order l w γ (-1) (u n))
    (he : ∀ n, Negligible l w γ (act H (u n) - (J n - lower K u n)))
    (p : ∀ n, Probe X D n) (n : ℕ) :
    Order l w γ 0 (u n) ∧ Negligible l w γ (chosen p u n - u n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hp (j : ℕ) (hj : j < n) : Order l w γ 0 (chosen p u j) :=
      (ih j hj).1.projection hγ (p j)
    have hg : ∀ᶠ s in l, Polynomial n (lower K (chosen p u) n s) :=
      lower_graded hG fun j _ => Eventually.of_forall fun s => projected (p j) (u j s)
    refine hH.recover hw hγ (p n) (hu n) ((hJ n).sub (lower_order hγ hK hp) hγ) ?_ ?_
    · have h₁ := lower_error hγ hK (z := chosen p u) (u := u) (n := n)
        (fun j hj => (ih j hj).2)
      rw [show act H (u n) - (J n - lower K (chosen p u) n) =
        act H (u n) - (J n - lower K u n) + (lower K (chosen p u) n - lower K u n) by abel]
      exact (he n).add h₁ hγ
    filter_upwards [hj n,hg] with s h₁ h₂
    exact h₁.sub h₂

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
