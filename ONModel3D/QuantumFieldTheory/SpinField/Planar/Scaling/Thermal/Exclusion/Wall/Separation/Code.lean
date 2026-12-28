module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Weak

/-! Recovery of a local charge reading from the individual label
events. A finite union of measuring windows is again a finite
measuring window. The tail is paid for only in the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter Critical Uniqueness
open scoped Classical Topology

private theorem clip (x y z b c : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (he : x = y+c*z) (a : ℝ) :
    |x - max 0 (min 1 (a+c*b))| ≤ |y-a| + |z-b| := by
  have hh : |x - (a+c*b)| ≤ |y-a| + |z-b| := by
    rw [he,add_sub_add_comm,← mul_sub]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2
  rcases le_total (a+c*b) 1 with h | h
  · rw [min_eq_right h]
    rcases le_total 0 (a+c*b) with h' | h'
    · rwa [max_eq_right h']
    rw [max_eq_left h',sub_zero,abs_of_nonneg hx.1]
    linarith only [(abs_le.mp hh).2,h']
  rw [min_eq_left h,max_eq_right zero_le_one,abs_of_nonpos (sub_nonpos.mpr hx.2)]
  linarith only [(abs_le.mp hh).1,h]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {t : ℝ} {h : Realizes ν S p u Q} {D : ι → Set Site}
  {a b w : ι → Reading} {c : ℝ}

theorem Strong.add (ha : Strong h l j t D a) (hb : Strong h l j t D b)
    (hS : IsRawField S) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (h₁ : ∀ i, Valid (a i)) (h₂ : ∀ i, Valid (b i)) (h₃ : ∀ i, Valid (w i))
    (he : ∀ i σ, w i σ = a i σ + c * b i σ) : Strong h l j t D w := by
  intro ε hε
  obtain ⟨F,hF⟩ := ha _ (half_pos hε)
  obtain ⟨G,hG⟩ := hb _ (half_pos hε)
  refine ⟨slide F G c,?_⟩
  filter_upwards [hF,hG] with i hi hi'
  have hs (σ : Spin) : (slide F G c).lattice h (j i) σ =
      max 0 (min 1 (F.lattice h (j i) σ + c * G.lattice h (j i) σ)) :=
    read_slide F G c (Annulus.read t (Window.normalized h (j i) σ))
  refine ⟨fun σ τ h' => ?_,?_⟩
  · rw [hs,hs,hi.1 h',hi'.1 h']
  refine lt_of_le_of_lt ?_ ((add_lt_add hi.2 hi'.2).trans_eq (add_halves ε))
  have hA := ((h₁ i).gap (lattice_valid h hS F (j i))).int vacuum
  have hB := ((h₂ i).gap (lattice_valid h hS G (j i))).int vacuum
  unfold loss
  rw [← integral_add hA hB]
  refine integral_mono (((h₃ i).gap (lattice_valid h hS (slide F G c) (j i))).int vacuum)
    (hA.add hB) fun σ => ?_
  change |w i σ - (slide F G c).lattice h (j i) σ| ≤ _
  rw [hs]
  exact clip _ _ _ _ _ ((h₃ i).2 σ) hc (he i σ) _

variable {Γ : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {L : ι → Spin → Γ} {f : Γ → ℝ}

def entry (L : ι → Spin → Γ) (g : Γ) (i : ι) : Reading := {σ | L i σ = g}.indicator 1

private def short (L : ι → Spin → Γ) (f : Γ → ℝ) (s : Finset Γ) (i : ι) : Reading :=
  {σ | L i σ ∈ s}.indicator (f ∘ L i)

private theorem valid_short (hl : ∀ i, Measurable (L i)) (hf : ∀ k, f k ∈ Set.Icc (0:ℝ) 1)
    (s : Finset Γ) (i : ι) : Valid (short L f s i) :=
  (show Valid (f ∘ L i) from
    ⟨(measurable_of_countable f).comp (hl i),fun _ => hf _⟩).mask (hl i s.measurableSet)

private theorem strong_short (hl : ∀ i, Measurable (L i)) (hf : ∀ k, f k ∈ Set.Icc (0:ℝ) 1)
    (hS : IsRawField S) (hs : ∀ k, Strong h l j t D (entry L k)) (s : Finset Γ) :
    Strong h l j t D (short L f s) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    let Z : Decision (Annulus t) := ⟨0,Fin.elim0,0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
    refine ⟨Z,.of_forall fun i => ⟨fun _ _ _ => rfl,?_⟩⟩
    have hZ (σ : Spin) : Z.lattice h (j i) σ = 0 := rfl
    simpa [loss,short,hZ] using hε
  | @insert k s hk ih =>
    refine ih.add (hs k) hS (hf k) (valid_short hl hf s) (fun i => ?_)
      (valid_short hl hf _) (fun i σ => ?_)
    · exact (show Valid (1 : Reading) from
        ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask (hl i (measurableSet_singleton k))
    by_cases hσ : L i σ = k
    · simp [short,entry,hσ,hk]
    by_cases hs' : L i σ ∈ s <;> simp [short,entry,hσ,hs']

theorem Tight.code (ht : Tight l L) (hl : ∀ i, Measurable (L i)) (hS : IsRawField S)
    (hs : ∀ k, Strong h l j t D (entry L k)) (hf : ∀ k, f k ∈ Set.Icc (0:ℝ) 1) :
    Strong h l j t D (fun i => f ∘ L i) := by
  intro ε hε
  obtain ⟨s,h₁⟩ := ht _ (half_pos hε)
  obtain ⟨F,hF⟩ := strong_short hl hf hS hs s _ (half_pos hε)
  refine ⟨F,?_⟩
  filter_upwards [h₁,hF] with i hi hi'
  have hv : Valid (f ∘ L i) := ⟨(measurable_of_countable f).comp (hl i),fun _ => hf _⟩
  have hw := valid_short hl hf s i
  have hm : loss vacuum (f ∘ L i) (short L f s i) < ε/2 := by
    refine lt_of_le_of_lt (miss_le ((hl i s.measurableSet).compl)
      (fun σ => ((hv.gap hw).2 σ).2) ?_) hi
    intro σ hσ
    have hz : L i σ ∈ s := Classical.byContradiction hσ
    simp [short,hz]
  exact ⟨hi'.1,(triangle hv hw (lattice_valid h hS F (j i))).trans_lt
    ((add_lt_add hm hi'.2).trans_eq (add_halves ε))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
