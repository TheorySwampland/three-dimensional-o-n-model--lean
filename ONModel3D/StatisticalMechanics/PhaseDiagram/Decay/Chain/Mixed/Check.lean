module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Expression

/-! Uniform bounds on the squares used during the four translations of the slab
principle. Each inner observable is a finite linear combination supported on one set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The labels of the inner observable all lie in `A`. -/
def Fits (i : Fin N) (κ L : ℝ) (R n : ℕ) (A : Finset Site) (W : List (Label N)) : Prop :=
  W.length ≤ n ∧ Table i κ L R W ∧ ∀ d ∈ W, d.site ∈ A

/-- At most `n` labels, on the side specified by `e`. -/
def Side (i : Fin N) (κ L : ℝ) (R n : ℕ) (m : Normal) (k : ℤ) (e : ℝ)
    (W : List (Label N)) : Prop :=
  W.length ≤ n ∧ Table i κ L R W ∧ ∀ d ∈ W, e * m.ht d.site + κ * R ≤ e * k

variable {R n : ℕ} {κ L l C M : ℝ} {m : Normal} {k : ℤ} {e : ℝ}
  {F : SpinConfiguration N → ℂ} {W : List (Label N)} {A : Finset Site}

theorem Expression.one (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    {P : List (Label N) → Prop} (hp : P W) (hC : 1 ≤ C) :
    Expression i j ν R P C (value i j ν R W) := by
  simpa only [Complex.ofReal_one,one_mul] using
    Expression.single i j ν R 1 hp ((abs_one (α := ℝ)).trans_le hC)

theorem Expression.echo_le (hF : Expression i j ν R (Side i κ L R n m k e) C F)
    (he : e = 1 ∨ e = -1) (hk : |(k:ℝ)| ≤ l * R)
    (hL : 0 ≤ L) (hl : 0 ≤ l) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hb : ∀ W : List (Label N), Table i κ (3 * L + l) R W → W.length ≤ 2 * n →
      |mean i j ν R W| ≤ M) :
    echo ν m k F ≤ C * (C * M) := by
  let Q (V : List (Label N)) := ∃ W, Side i κ L R n m k e W ∧
    V = (W.map (Label.push (m.mirror k))).map Label.flip
  have hG := hF.mirror m k (Q := Q) fun W hw => ⟨W,hw,rfl⟩
  have h1 : echo ν m k F = (∫ σ, F σ * conj (F (σ ∘ m.mirror k)) ∂ν.toMeasure).re :=
    integral_re ((hF.continuous.mul hG.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [h1]
  refine (le_abs_self _).trans (hF.pair hG hC hM ?_)
  rintro V ⟨hv,hV,hs⟩ _ ⟨W,⟨hw,hW,ht⟩,rfl⟩
  refine hb _ ((hV.mono le_rfl (show L ≤ 3 * L + l by linarith)).append
    (hW.move (m.mirror_isometry k) (fun d hd => ?_)).flip (fun d hd u hu => ?_)) ?_
  · refine (norm_mirror_le m k d.site).trans ?_
    linarith [hW.size d hd]
  · obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hu
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hw'
    exact mirror_far he (hs _ hd) (ht _ hv')
  · simp only [List.length_append,List.length_map]
    omega

theorem moved_value (V : List (Label N)) (v : Site) :
    moved (value i j ν R V) v = value i j ν R (V.map (Label.push (v + ·))) :=
  funext fun σ => (value_push _ V σ).symm

theorem pushed {V : List (Label N)} {P : Site → Prop} {v : Site}
    (h : ∀ x ∈ support V, P (v + x)) :
    ∀ d ∈ V.map (Label.push (v + ·)), P d.site := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
  exact h _ (mem_support.mpr ⟨u,hu,rfl⟩)

/-- Bounds for the inner word with either side, either side by itself, and both together. -/
theorem checked (hF : Expression i j ν R (Fits i κ L R n A) C F)
    (hL : 0 ≤ L) (hl : 0 ≤ l) (hC : 1 ≤ C) (hM : 0 ≤ M)
    (hb : ∀ W : List (Label N), Table i κ (3 * (L + l) + l) R W → W.length ≤ 2 * (2 * n) →
      |mean i j ν R W| ≤ M) {U : Bool → List (Label N)}
    (hn : ∀ t, (U t).length ≤ n) (hU : ∀ t, Table i κ L R (U t)) :
    Checked ν κ l R A F (fun t => support (U t)) (fun t => value i j ν R (U t)) (C * (C * M)) := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hm (t : Bool) (v : Site) (hv : ‖v‖ ≤ l * R) :
      Table i κ (L+l) R ((U t).map (Label.push (v + ·))) :=
    (hU t).move (isometry_add_left _) fun d hd => (norm_add_le _ _).trans
      (by linarith [(hU t).size d hd])
  have apply_bound {G : SpinConfiguration N → ℂ} {m : Normal} {k : ℤ} {e : ℝ}
      (he : e = 1 ∨ e = -1) (hk : |(k:ℝ)| ≤ l * R)
      (hG : Expression i j ν R (Side i κ (L+l) R (2*n) m k e) C G) : echo ν m k G ≤ C * (C * M) :=
    hG.echo_le he hk (add_nonneg hL hl) hl hc hM hb
  refine ⟨fun m k t v e he hk hv hA hB hd => ?_,fun m k t v e he hk hv hB => ?_,
    fun m k u v e he hk hu hv hB hB' hd => ?_⟩
  · rw [moved_value]
    refine apply_bound he hk (hF.append ?_)
    rintro W ⟨hw,hW,hs⟩
    refine ⟨?_,(hW.mono le_rfl (le_add_of_nonneg_right hl)).append (hm t v hv) ?_,?_⟩
    · simp only [List.length_append,List.length_map]
      have := hn t
      omega
    · intro d hd' f hf
      rw [dist_comm]
      exact pushed (P := fun x => ∀ y ∈ A, κ * R ≤ dist x y) hd f hf _ (hs d hd')
    · intro d hd'
      exact (List.mem_append.mp hd').elim (fun h => hA _ (hs _ h)) (pushed (P := fun x => e * m.ht x + κ * R ≤ e * k) hB _)
  · rw [moved_value]
    refine apply_bound he hk (Expression.one _ _ _ _ ⟨?_,hm t v hv,pushed (P := fun x => e * m.ht x + κ * R ≤ e * k) hB⟩ hC)
    rw [List.length_map]
    exact (hn t).trans (by omega)
  · simp only [moved_value,← value_append]
    refine apply_bound he hk (Expression.one _ _ _ _ ⟨?_,(hm false u hu).append (hm true v hv) ?_,?_⟩ hC)
    · simp only [List.length_append,List.length_map]
      exact (Nat.add_le_add (hn false) (hn true)).trans_eq (two_mul n).symm
    · intro d hd' f hf
      have h1 := pushed (P := fun x => ∀ y ∈ support (U true), κ * R ≤ dist x (v + y)) hd d hd'
      exact pushed (P := fun y => κ * R ≤ dist d.site y) h1 f hf
    · intro d hd'
      exact (List.mem_append.mp hd').elim (pushed (P := fun x => e * m.ht x + κ * R ≤ e * k) hB _) (pushed (P := fun x => e * m.ht x + κ * R ≤ e * k) hB' _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
