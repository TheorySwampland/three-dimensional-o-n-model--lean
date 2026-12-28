module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moves
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Volume

/-!
# A smeared overlap as an average of words

The product of the smeared overlaps is the average over all choices of one
site in each cube. For each choice the letters form a word with one mirror
image for every spin, and its reading converges along moving sites.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement.Fold (leg M M_apply)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Lattice.Bound (Base)
open Functional (Word word mirror flip)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a b m n : ℕ}
  {r h : ℕ → ℕ}

/-- The mirror pairs at chosen sites, in magnetic units. -/
def pairs (z : Spacing → Spacing) (r : ℕ) (i : Fin m → Fin 2) (x : Fin m → Site) : Observable :=
  ∏ k, (z (mesh r)).val ^ 2 • overlap (i k) (x k)

/-- Letters at chosen sites. -/
def head (z : Spacing → Spacing) (r : ℕ) (l : Fin n → Base) (x : Fin n → Site) : Observable :=
  ∏ k, shift (x k) (slot z r (l k))

/-- The product of averages is the average of the products. -/
theorem smears_average (z : Spacing → Spacing) (r ρ : ℕ) (c : Fin m → Site) (i : Fin m → Fin 2) :
    smears z r ρ c i = ((Fintype.piFinset fun _ : Fin m => box ρ).card : ℝ)⁻¹ •
      ∑ v ∈ Fintype.piFinset fun _ : Fin m => box ρ, pairs z r i fun k => c k + v k := by
  have he (k : Fin m) : smear z r ρ (c k) (i k) =
      ((box ρ).card : ℝ)⁻¹ • ∑ v ∈ box ρ, (z (mesh r)).val ^ 2 • overlap (i k) (c k + v) := by
    rw [smear, ← Finset.smul_sum, smul_smul, div_eq_inv_mul]
  unfold smears
  simp only [he]
  rw [Finset.prod_smul, Finset.prod_univ_sum, Fintype.card_piFinset, Finset.prod_const,
    Finset.prod_const, Nat.cast_pow, inv_pow]
  rfl

theorem slot_shift (z : Spacing → Spacing) (r : ℕ) (i : Fin 2) (x : Site) :
    shift x (slot z r (.inl i)) = (z (mesh r)).val • leg i x := by
  funext σ
  change (z (mesh r)).val * (σ (x + 0)).val i = (z (mesh r)).val * (σ x).val i
  rw [add_zero]

/-- The head and the pairs as one word of letters. -/
theorem head_pairs (z : Spacing → Spacing) (r : ℕ) (l : Fin n → Base) (s : Fin n → Site)
    (i : Fin m → Fin 2) (x : Fin m → Site) :
    head z r l s * pairs z r i x =
      ∏ k, shift ((Fin.append s (Fin.append x fun k => M (x k)) : Fin (n + (m + m)) → Site) k)
        (slot z r ((Fin.append l (Fin.append (.inl ∘ i) (.inl ∘ i)) :
          Fin (n + (m + m)) → Base) k)) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  refine congrArg₂ (· * ·) rfl ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Function.comp_apply, slot_shift, slot_shift, smul_mul_smul_comm, ← sq]
  rfl

theorem word_append {m n : ℕ} (l : Fin n → Base) (l' : Fin m → Base) (y : Config 2 n)
    (y' : Config 2 m) : word (Fin.append l l') (Fin.append y y') = word l y + word l' y' := by
  unfold Functional.word
  have he : (fun k => ((Fin.append l l' k, Fin.append y y' k) : Functional.Letter)) =
      Fin.append (fun k => (l k, y k)) fun k => (l' k, y' k) := by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  rw [he, Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_fin_append,
    ← Multiset.coe_add]

theorem position_mirror (t : Spacing) (x : Site) : position t (M x) = mirror (position t x) := by
  funext i
  by_cases hi : i = 0
  · subst i
    rw [Functional.mirror_zero_coord]
    simp [position, M_apply]
  · rw [Functional.mirror_ne_coord _ hi]
    simp [position, M_apply, hi]

theorem mirror_continuous : Continuous mirror := by
  unfold mirror
  exact continuous_id.update 0 (continuous_apply 0).neg

/-- The word of a head and of the spins with their mirror images. -/
def full (l : Fin n → Base) (q : Config 2 n) (i : Fin m → Fin 2) (p : Config 2 m) : Word :=
  word l q + (word (.inl ∘ i) p + flip (word (.inl ∘ i) p))

/-- The reading of a head with pairs converges along moving sites. -/
theorem head_moves (hm : Moves ν z a b r h) (l : Fin n → Base) {q : Config 2 n}
    (i : Fin m → Fin 2) {p : Config 2 m}
    (hi : Function.Injective (Fin.append q (Fin.append p fun k => mirror (p k))))
    {s : ℕ → Fin n → Site} {x : ℕ → Fin m → Site}
    (hs : Tendsto (fun j => position (mesh (r j)) ∘ s j) (hyperfilter ℕ) (𝓝 q))
    (hx : Tendsto (fun j => position (mesh (r j)) ∘ x j) (hyperfilter ℕ) (𝓝 p)) :
    Tendsto (ratio ν a b r h fun j => head z (r j) l (s j) * pairs z (r j) i (x j))
      (hyperfilter ℕ) (𝓝 (functional ν z a b r h (full l q i p))) := by
  have ht : Tendsto (fun j => position (mesh (r j)) ∘
      (Fin.append (s j) (Fin.append (x j) fun k => M (x j k)) : Fin (n + (m + m)) → Site))
      (hyperfilter ℕ) (𝓝 (Fin.append q (Fin.append p fun k => mirror (p k)))) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Function.comp_apply, Fin.append_left]
      exact (tendsto_pi_nhds.mp hs) k
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Function.comp_apply, Fin.append_right, Fin.append_left]
        exact (tendsto_pi_nhds.mp hx) k
      · simp only [Function.comp_apply, Fin.append_right, position_mirror]
        exact (mirror_continuous.tendsto _).comp ((tendsto_pi_nhds.mp hx) k)
  have hh := hm (Fin.append l (Fin.append (.inl ∘ i) (.inl ∘ i))) _ hi _ ht
  have hw : word (Fin.append l (Fin.append (.inl ∘ i) (.inl ∘ i)))
      (Fin.append q (Fin.append p fun k => mirror (p k))) = full l q i p := by
    rw [word_append, word_append]
    exact congrArg (word l q + ·) (congrArg (word (.inl ∘ i) p + ·)
      (Functional.flip_word (.inl ∘ i) p).symm)
  rw [hw] at hh
  refine hh.congr fun j => ?_
  unfold ratio
  simp only [head_pairs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
