module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfSpace
public import NonzeroQFT.MirrorField

/-! The lattice word and its reflected product for a general physical
mirror. Both halves may contain arbitrary degrees and labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (ReflectionPositive)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (FieldMirror latticePoint)
open Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n k : ℕ} {m : FieldMirror}

/-- Every argument lies on the open positive side. The reflected form
allows all orderings of these arguments. -/
def half (m : FieldMirror) : Region := fun n => {x : Config 2 n | ∀ i, 0 < m.level (x i)}

def localSide (m : FieldMirror) (r : ℕ) : Set Site := {x ∈ box r | 0 < m.height x}

/-- The two properties used to pass a reflected square to the continuum. -/
structure MirrorState (ν : ProbabilityMeasure (SpinConfiguration N)) (m : FieldMirror) : Prop where
  preserving : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ m.site)
    ν.toMeasure ν.toMeasure
  positive : ReflectionPositive ν.toMeasure {x | 0 < m.height x} m.site

theorem mirror_depends (ν : ProbabilityMeasure (SpinConfiguration N))
    (a : Spacing) (r : ℕ) (l : Fin n → Fin N) {f : Test 2 n}
    (hf : tsupport ⇑f ⊆ half m n) :
    DependsOn (word ν a r l f) (localSide m r) := by
  intro σ τ he
  apply Finset.sum_congr rfl
  intro z _
  let u (i : Fin n) := (z i).val
  change wordTerm ν a l f u σ = wordTerm ν a l f u τ
  by_cases hzero : f (jointPoint a u) = 0
  · simp only [wordTerm,hzero,mul_zero]
  have heq (i : Fin n) : σ (u i) = τ (u i) := by
    apply he _ ⟨(z i).property,?_⟩
    have hp : 0 < m.level (latticePoint a.val (u i)) := hf (subset_tsupport _ hzero) i
    rw [m.level_grid] at hp
    exact_mod_cast (pos_of_mul_pos_right hp a.property.le : 0 < (m.height (u i) : ℝ))
  simp only [wordTerm,heq]

theorem mirror_tensor (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (r : ℕ) (l : Fin n → Fin N) (q : Fin k → Fin N) {f : Test 2 n} {g : Test 2 k}
    {h : Test 2 (n+k)} (he : ReflectedRelation m.reflect f g h)
    (σ : SpinConfiguration N) :
    word ν a r (Fin.append l q) h σ =
      conj (word ν a r l f (σ ∘ m.site)) * word ν a r q g σ := by
  let ρ : Equiv.Perm ↥(box r) := m.boxSite r
  let e : ((Fin n → ↥(box r)) × (Fin k → ↥(box r))) ≃ (Fin (n+k) → ↥(box r)) :=
    (Equiv.prodCongr (Equiv.piCongrRight fun _ => ρ)
      (Equiv.refl (Fin k → ↥(box r)))).trans (Fin.appendEquiv n k)
  unfold word
  rw [map_sum, Finset.sum_mul_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  have hleft (i : Fin n) : (e (z,y) (Fin.castAdd k i)).val = m.site (z i).val := by
    change (Fin.append (fun j => ρ (z j)) y (Fin.castAdd k i)).val = _
    rw [Fin.append_left]
    rfl
  have hright (i : Fin k) : (e (z,y) (Fin.natAdd n i)).val = (y i).val := by simp [e]
  have m2 (x : Site) : m.site (m.site x) = x := m.invol x
  unfold wordTerm jointPoint
  rw [he _]
  simp only [Fin.prod_univ_add,hleft,hright,Fin.append_left,Fin.append_right,m.reflect_grid,
    m2,Function.comp_apply,pow_add,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

/-- A finite complex reading on the positive side is a single reflected
square. Reality uses the symmetry of the law, and positivity uses the two
real projections of the same reading. -/
theorem MirrorState.complex (h : MirrorState ν m) (r : ℕ) (A : SpinConfiguration N → ℂ)
    (ha : Continuous A) (hd : DependsOn A (localSide m r)) :
    let q := ∫ σ, conj (A (σ ∘ m.site)) * A σ ∂ν.toMeasure
    q.im = 0 ∧ 0 ≤ q.re := by
  let T (σ : SpinConfiguration N) := σ ∘ m.site
  let G (σ : SpinConfiguration N) := conj (A (T σ)) * A σ
  have ht : Continuous T := continuous_pi fun x => continuous_apply (m.site x)
  have hg : Continuous G := (Complex.continuous_conj.comp (ha.comp ht)).mul ha
  change (∫ σ, G σ ∂ν.toMeasure).im = 0 ∧ 0 ≤ (∫ σ, G σ ∂ν.toMeasure).re
  constructor
  · apply Complex.conj_eq_iff_im.mp
    rw [← integral_conj]
    have hi := integral_map h.preserving.aemeasurable hg.aestronglyMeasurable
    rw [h.preserving.map_eq] at hi
    refine Eq.trans ?_ hi.symm
    apply integral_congr_ae
    filter_upwards with σ
    have h₂ : T (T σ) = σ := funext fun x => congrArg σ (m.invol x)
    change conj (G σ) = G (T σ)
    unfold G
    rw [h₂,map_mul,starRingEnd_self_apply,mul_comm]
  · let V (p : ℂ → ℝ) (σ : SpinConfiguration N) := p (A σ) * p (A (T σ))
    have hV (p : ℂ → ℝ) (hp : Continuous p) : Integrable (V p) ν.toMeasure ∧
        0 ≤ ∫ σ, V p σ ∂ν.toMeasure := by
      have hc := hp.comp ha
      have hf : (localSide m r).Finite := (box r).finite_toSet.subset fun _ hx => hx.1
      exact ⟨(hc.mul (hc.comp ht)).integrable_of_hasCompactSupport (.of_compactSpace _),
        h.positive _ hf (fun _ hx => hx.2) (p ∘ A)
          ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),
            fun _ _ he => congrArg p (hd he)⟩⟩
    have he (σ) : RCLike.re (G σ) = V Complex.re σ + V Complex.im σ := by
      change (G σ).re = _
      simp [G,V,Complex.mul_re,mul_comm]
    obtain ⟨hr,hr'⟩ := hV _ Complex.continuous_re
    obtain ⟨hi,hi'⟩ := hV _ Complex.continuous_im
    change 0 ≤ RCLike.re (∫ σ, G σ ∂ν.toMeasure)
    rw [← integral_re (hg.integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp_rw [he]
    rw [integral_add hr hi]
    exact add_nonneg hr' hi'

theorem MirrorState.finite (hr : MirrorState ν m) (b : Spacing) (r k : ℕ)
    (n : Fin k → ℕ) (l : (i : Fin k) → Fin (n i) → Fin N)
    (f : (i : Fin k) → Test 2 (n i)) (hf : ∀ i, tsupport ⇑(f i) ⊆ half m (n i))
    (h : (i j : Fin k) → Test 2 (n i + n j))
    (hh : ∀ i j, ReflectedRelation m.reflect (f i) (f j) (h i j)) :
    let q := ∑ i, ∑ j, jointSum ν b (box r) (Fin.append (l i) (l j)) (h i j)
    q.im = 0 ∧ 0 ≤ q.re := by
  let A (σ : SpinConfiguration N) := ∑ i, word ν b r (l i) (f i) σ
  have ha : Continuous A := continuous_finsetSum _ fun i _ => continuous_word _ _ _ _ _
  have hd : DependsOn A (localSide m r) := fun _ _ he =>
    Finset.sum_congr rfl fun i _ => mirror_depends ν b r (l i) (hf i) he
  let B (i j : Fin k) := word ν b r (Fin.append (l i) (l j)) (h i j)
  have hi (i j) : Integrable (B i j) ν.toMeasure :=
    (continuous_word _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : conj (A (σ ∘ m.site)) * A σ = ∑ i, ∑ j, B i j σ := by
    unfold A
    rw [map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (mirror_tensor ν b r (l i) (l j) (hh i j) σ).symm
  have hiq : (∫ σ, conj (A (σ ∘ m.site)) * A σ ∂ν.toMeasure) =
      ∑ i, ∑ j, jointSum ν b (box r) (Fin.append (l i) (l j)) (h i j) := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => integral_word _ _ _ _ _
  have hp := hr.complex r A ha hd
  dsimp only at hp ⊢
  rwa [hiq] at hp

theorem MirrorState.form {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}
    (hr : MirrorState ν m) (hM : JointConvergence ν a M L) :
    PositiveForm M m.reflect (half m) := by
  have := hM.neBot
  intro k n l f hf h hh
  let q (p : ℕ × ℕ) :=
    ∑ i, ∑ j, jointSum ν (a p.1) (box p.2) (Fin.append (l i) (l j)) (h i j)
  have hq : Tendsto q L (𝓝 (∑ i, ∑ j, M (n i+n j) (Fin.append (l i) (l j)) (h i j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hM.tendsto _ _ _
  have hp (p) : (q p).im = 0 ∧ 0 ≤ (q p).re := hr.finite _ _ k n l f hf h hh
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (Complex.continuous_im.continuousAt.tendsto.comp hq)
    tendsto_const_nhds (Eventually.of_forall fun p => (hp p).1),
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq)
      (Eventually.of_forall fun p => (hp p).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
