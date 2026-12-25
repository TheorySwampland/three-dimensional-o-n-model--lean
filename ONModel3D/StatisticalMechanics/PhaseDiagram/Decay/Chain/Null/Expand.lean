module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Split

/-! Expansion of the windows of a word over their sites, item 4 of the survey: a bound for all
words of labels at sites gives a bound for all words of the same length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {R : ℕ}
  {κ L C η : ℝ} {W : List Atom} {F : SpinConfiguration N → ℂ}

/-- A label at a site: a double one or an ordinary one, and its sign. -/
def mark (v : Bool × Bool × Site) : Atom :=
  if v.1 then .pole v.2.1 v.2.2 else .site v.2.1 v.2.2

theorem mark_region {v : Bool × Bool × Site} {x : Site} (hx : x ∈ (mark v).region) :
    x = v.2.2 := by
  obtain ⟨t,s,y⟩ := v
  cases t
  · exact Finset.mem_singleton.mp (Finsupp.support_single_subset (show x ∈ (Finsupp.single y (1:ℝ)).support from hx))
  · exact Finset.mem_singleton.mp (show x ∈ ({y} : Finset Site) from hx)

theorem mark_weight (v : Bool × Bool × Site) : (mark v).weight ≤ 1 := by
  obtain ⟨t,s,y⟩ := v
  cases t <;> simp [mark,Atom.weight,Atom.site]

theorem against_smul (s : Bool) (r : ℝ) (x : Site) (W : List Atom) :
    against i j ν R F (.wave s (Finsupp.single x r) :: W) =
      r * against i j ν R F (.site s x :: W) := by
  have h (σ : SpinConfiguration N) : F σ * value i j ν R (.wave s (Finsupp.single x r) :: W) σ =
      (r:ℂ) * (F σ * value i j ν R (.site s x :: W) σ) := by
    have h1 : signed s ((r:ℂ) * coord i j (σ x)) = r * signed s (coord i j (σ x)) := by
      cases s <;> simp [signed]
    simp only [value,List.map_cons,List.prod_cons,Atom.site,Atom.value]
    rw [Finsupp.sum_single_index (by simp),Finsupp.sum_single_index (by simp),h1,
      Complex.ofReal_one,one_mul]
    ring
  simp only [against,h]
  rw [integral_const_mul,Complex.re_ofReal_mul]

/-- A window is the sum of its sites. -/
theorem against_sum (hF : Continuous F) (s : Bool) (w : Site →₀ ℝ) (W : List Atom) :
    against i j ν R F (.wave s w :: W) =
      w.sum fun x r => r * against i j ν R F (.site s x :: W) := by
  induction w using Finsupp.induction_linear with
  | zero =>
    have h := against_smul (i := i) (j := j) (ν := ν) (R := R) (F := F) s 0 0 W
    rw [Finsupp.single_zero,zero_mul] at h
    rw [h,Finsupp.sum_zero_index]
  | add f g hf hg =>
    rw [against_add hF,hf,hg,Finsupp.sum_add_index' (by simp) (by intros; ring)]
  | single x r => rw [against_smul,Finsupp.sum_single_index (by simp)]

theorem against_window (hF : Continuous F) {s : Bool} {w : Site →₀ ℝ} {W : List Atom} {M : ℝ}
    (hM : ∀ x ∈ w.support, |against i j ν R F (.site s x :: W)| ≤ M) :
    |against i j ν R F (.wave s w :: W)| ≤ (Atom.wave s w).weight * M := by
  rw [against_sum hF,Atom.weight,Finsupp.sum,Finsupp.sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)

theorem expand_bound (hF : Continuous F) (n : ℕ) (hη : 0 ≤ η)
    (h : ∀ V : List (Bool × Bool × Site), V.length ≤ n → Spread κ L 1 R (V.map mark) →
      (∀ v ∈ V, ∃ d ∈ W, v.2.2 ∈ d.region) → |against i j ν R F (V.map mark)| ≤ η)
    (hn : W.length ≤ n) (hS : Spread κ L C R W) :
    |against i j ν R F W| ≤ max C 1 ^ W.length * η := by
  have hC : 1 ≤ max C 1 := le_max_right _ _
  suffices h1 : ∀ (U : List Atom) (V : List (Bool × Bool × Site)), (∀ d ∈ U, d ∈ W) →
      V.length + U.length ≤ n → Spread κ L (max C 1) R (V.map mark ++ U) →
      (∀ v ∈ V, ∃ d ∈ W, v.2.2 ∈ d.region) →
        |against i j ν R F (V.map mark ++ U)| ≤ max C 1 ^ U.length * η by
    refine h1 W [] (fun _ h => h) (by simpa using hn) ⟨fun a ha => ?_,hS.apart⟩ (by simp)
    exact ⟨(hS.bounded a ha).1.trans (le_max_left _ _),(hS.bounded a ha).2⟩
  intro U
  induction U with
  | nil =>
    intro V _ h2 h3 h4
    simp only [List.append_nil] at h3 ⊢
    have h5 : Spread κ L 1 R (V.map mark) := ⟨fun a ha => ⟨by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      exact mark_weight v,(h3.bounded a ha).2⟩,h3.apart⟩
    simpa using h V (by simpa using h2) h5 h4
  | cons d U ih =>
    intro V hU h2 h3 h4
    have hp (d' : Atom) : (V.map mark ++ d' :: U).Perm (d' :: (V.map mark ++ U)) :=
      List.perm_middle
    have h6 (v : Bool × Bool × Site) (hv : v.2.2 ∈ d.region) :
        |against i j ν R F (mark v :: (V.map mark ++ U))| ≤ max C 1 ^ U.length * η := by
      refine ih (v :: V) (fun e he => hU e (List.mem_cons_of_mem _ he)) ?_ ?_ ?_
      · simp only [List.length_cons] at h2 ⊢
        omega
      · have h8 := h3.perm (hp d)
        obtain ⟨h9,h10⟩ := List.pairwise_cons.mp h8.apart
        refine ⟨fun a ha => ?_,List.pairwise_cons.mpr ⟨fun a ha x hx =>
          h9 a ha x (mark_region hx ▸ hv),h10⟩⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨(mark_weight v).trans (le_max_right _ _),fun x hx =>
            (h8.bounded d List.mem_cons_self).2 x (mark_region hx ▸ hv)⟩
        · exact h8.bounded a (List.mem_cons_of_mem _ ha)
      · exact fun e he => (List.mem_cons.mp he).elim
          (fun h => ⟨d,hU d List.mem_cons_self,h ▸ hv⟩) (h4 e)
    rw [against_perm (hp d),List.length_cons,pow_succ]
    have h7 : 0 ≤ max C 1 ^ U.length * η := by positivity
    cases d with
    | pole s x =>
      refine (h6 (true,s,x) (Finset.mem_singleton_self x)).trans ?_
      nlinarith
    | wave s w =>
      refine (against_window hF fun x hx => h6 (false,s,x) hx).trans ?_
      have h8 := ((h3.perm (hp _)).bounded _ List.mem_cons_self).1
      exact (mul_le_mul_of_nonneg_right h8 h7).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
