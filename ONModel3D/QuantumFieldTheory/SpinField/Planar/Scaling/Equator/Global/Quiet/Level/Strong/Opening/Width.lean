module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Screened
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Countable
import UniqueCFT.Conformal.Modular.Table.Jump
import Mathlib.Tactic.Linarith

/-! Simultaneous choices of a cut width. First take exact duality along
countably many sloping lines. For every remaining radius it holds on
a dense set of widths. Right regularity supplies all but countably
many of the other widths. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Set Filter MeasureTheory
open Equator.Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarLocal)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular.Table (RightRegular countable_jump)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : Set ℂ}

theorem DualAt.exterior (h : DualAt M D) (hm : PlanarLocal M) (ho : IsOpen D) :
    DualAt M (closure D)ᶜ := by
  have hi : D ⊆ (closure (closure D)ᶜ)ᶜ := by
    rw [← interior_eq_compl_closure_compl]
    exact interior_maximal subset_closure ho
  refine le_antisymm ((anti (hm.isotone hi)).trans ?_) ?_
  · unfold DualAt at h
    rw [← h,VonNeumannAlgebra.commutant_commutant]
  exact hm.locality (Set.disjoint_left.mpr fun _ hx hy => hy (subset_closure hx))

namespace Opening

variable [TopologicalSpace.SeparableSpace H] {a b : ℝ} {E : ℝ → Set ℂ}

theorem dense_width (hm : PlanarLocal M) (he : MonotoneOn E (Ioo a b))
    (hd : ∀ s ∈ Ioo a b, ∀ t > s, ∃ u ∈ Ioo a b, s < u ∧ u < t ∧ DualAt M (E u)) :
    {s ∈ Ioo a b | ¬ DualAt M (E s)}.Countable := by
  let Q (t : ℝ) := {z | ∃ s ∈ Ioo a b, s ≤ t ∧ z ∈ E s}
  have hQ : Monotone Q := by
    rintro t u htu z ⟨s,hs,hst,hz⟩
    exact ⟨s,hs,hst.trans htu,hz⟩
  have eq {s : ℝ} (hs : s ∈ Ioo a b) : Q s = E s := by
    refine Subset.antisymm ?_ (fun _ hx => ⟨s,hs,le_rfl,hx⟩)
    rintro z ⟨v,hv,hvs,hz⟩
    exact he hv hs hvs hz
  let N := M ∘ Q
  have hn : Monotone N := hm.isotone.comp hQ
  refine (countable_jump hn).mono ?_
  rintro s ⟨hs,hne⟩ hj
  apply hne
  have hr : RightRegular N s := hj
  refine le_antisymm ?_ (hm.locality (Set.disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)))
  rw [← eq hs]
  apply hr.2
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨u,hu,hsu,hut,hU⟩ := hd s hs t ht
  have he' : N u = (M (closure (E u))ᶜ).commutant := by
    change M (Q u) = _
    rw [eq hu]
    exact Eq.symm hU
  refine le_trans ?_ (hn hut.le)
  rw [he']
  exact anti (hm.isotone (compl_subset_compl.mpr (closure_mono ((hQ hsu.le).trans (eq hu).le))))

variable {I : Set ℝ} {D : ℝ → ℝ → Set ℂ}

/-- Two parameters whose joint increase moves the entire boundary. -/
structure Nested (I : Set ℝ) (a b : ℝ) (D : ℝ → ℝ → Set ℂ) : Prop where
  bounded : ∀ r ∈ I, ∀ w ∈ Ioo a b, Bornology.IsBounded (D r w)
  opened : ∀ r ∈ I, ∀ w ∈ Ioo a b, IsOpen (D r w)
  point : ∀ r ∈ I, ∀ w ∈ Ioo a b, (D r w).Nonempty
  mono : ∀ r ∈ I, MonotoneOn (D r) (Ioo a b)
  inside : ∀ r ∈ I, ∀ s ∈ I, r < s →
    ∀ u ∈ Ioo a b, ∀ w ∈ Ioo a b, u < w → closure (D r u) ⊆ D s w

variable {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem Nested.exception (h : Nested I a b D) (q : Lower.Source G τ V) :
    {r ∈ I | ¬ {w ∈ Ioo a b | ¬ DualAt (planeNet G.net) (D r w)}.Countable}.Countable := by
  let J (p : ℚ) := {r ∈ I | r + p ∈ Ioo a b}
  let F (p : ℚ) (r : ℝ) := D r (r+p)
  let bad (p : ℚ) := {r ∈ J p | ¬ DualAt (planeNet G.net) (F p r)}
  have he (p : ℚ) : (bad p).Countable :=
    Refined.Dual.countable_exception q (I := J p) (D := F p)
      (fun _ hr => h.bounded _ hr.1 _ hr.2)
      (fun _ hr => h.opened _ hr.1 _ hr.2)
      (fun _ hr => h.point _ hr.1 _ hr.2)
      (fun _ hr _ hs hlt => h.inside _ hr.1 _ hs.1 hlt _ hr.2 _ hs.2 (add_lt_add_left hlt _))
  refine (Set.countable_iUnion he).mono ?_
  rintro r ⟨hr,hne⟩
  by_contra hbad
  apply hne
  refine dense_width q.planar (h.mono r hr) ?_
  intro s hs t ht
  obtain ⟨p,hp,hu⟩ := exists_rat_btwn
    (show s-r < min b t - r by linarith only [lt_min hs.2 ht])
  have h₁ : s < r+p := by linarith only [hp]
  have h₂ : r+p < min b t := by linarith only [hu]
  have h₃ : r+p ∈ Ioo a b := ⟨hs.1.trans h₁,(lt_min_iff.mp h₂).1⟩
  refine ⟨r+p,h₃,h₁,(lt_min_iff.mp h₂).2,?_⟩
  exact Classical.byContradiction fun hn =>
    hbad (Set.mem_iUnion.mpr ⟨p,⟨hr,h₃⟩,hn⟩)


theorem Nested.ae_width (h : Nested I a b D) (q : Lower.Source G τ V) :
    ∀ᵐ r : ℝ, r ∈ I → {w ∈ Ioo a b | ¬ DualAt (planeNet G.net) (D r w)}.Countable := by
  rw [ae_iff]
  simp only [not_forall,exists_prop]
  exact (h.exception q).measure_zero volume

omit [TopologicalSpace.SeparableSpace H] in
theorem reversed_width {E : ℝ → Set ℂ}
    (h : {w ∈ Ioo (-b) (-a) | ¬ DualAt M (E (-w))}.Countable) :
    {w ∈ Ioo a b | ¬ DualAt M (E w)}.Countable := by
  refine (h.image Neg.neg).mono ?_
  rintro w ⟨hw,he⟩
  exact ⟨-w,⟨⟨neg_lt_neg hw.2,neg_lt_neg hw.1⟩,by rwa [neg_neg]⟩,neg_neg _⟩

theorem common_width (q : Lower.Source G τ V) (hab : a < b) {B C : ℝ → ℝ → Set ℂ}
    (hd : Nested I (-b) (-a) (fun r s => D r (-s)))
    (hb : Nested I (-b) (-a) (fun r s => B r (-s)))
    (hc : Nested I a b C) :
    ∀ᵐ r : ℝ, r ∈ I → ∃ w ∈ Ioo a b, DualAt (planeNet G.net) (D r w) ∧
      DualAt (planeNet G.net) (B r w) ∧ DualAt (planeNet G.net) (C r w) := by
  filter_upwards [hd.ae_width q,hb.ae_width q,hc.ae_width q] with r hd' hb' hc' hr
  have hh := ((reversed_width (E := D r) (hd' hr)).union
    (reversed_width (E := B r) (hb' hr))).union (hc' hr)
  by_contra h
  have hz : (Ioo a b).Countable := by
    refine hh.mono fun w hw => ?_
    by_cases h₁ : DualAt (planeNet G.net) (D r w)
    · by_cases h₂ : DualAt (planeNet G.net) (B r w)
      · exact Or.inr ⟨hw,fun h₃ => h ⟨w,hw,h₁,h₂,h₃⟩⟩
      exact Or.inl (Or.inr ⟨hw,h₂⟩)
    exact Or.inl (Or.inl ⟨hw,h₁⟩)
  have he := hz.measure_zero volume
  rw [Real.volume_Ioo] at he
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' he

end Opening
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
