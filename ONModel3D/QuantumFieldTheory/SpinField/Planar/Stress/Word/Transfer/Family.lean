module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Mirror

/-! A uniform family of holomorphic disks from reflected product bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState translate)
open scoped Topology

variable {m : ℕ} {a : ℕ → Spacing} {X : ℕ → Fin m → Observable}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

def pack {ι α : Type} [Fintype ι] (Y : ι → α) : Fin (Fintype.card ι) → α :=
  Y ∘ (Fintype.equivFin ι).symm

def doubledReading (n : Normal) (Y : Fin m → Observable) (S : Finset (Fin m)) :
    S ⊕ S → Observable :=
  Sum.elim (fun i => Y i) (fun i => n.reflect 0 (Y i))

private theorem mirror_translate (n : Normal) (d : ℤ) (x : Site) (σ : SpinConfiguration 2) :
    translate x (σ ∘ n.mirror d) = (translate (n.mirror d x) σ) ∘ n.mirror 0 := by
  funext y
  simp only [translate, Function.comp_apply]
  apply congrArg σ
  rw [Normal.mirror, Normal.mirror, Normal.mirror, map_add,
    show d - (n.ht x + n.ht y) = d - n.ht x + (0 - n.ht y) by ring, add_smul]
  abel

theorem reflect_group (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : Normal) (d : ℤ)
    (Y : Fin m → Observable) (x : Fin m → Site) (S : Finset (Fin m)) :
    reflect n ν.toMeasure d (group Y x S) (group Y x S) =
      productWord ν (pack (doubledReading n Y S)) (pack (doubled n d x S)) := by
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  let R (i : S ⊕ S) := doubledReading n Y S i (translate (doubled n d x S i) σ)
  change group Y x S σ * group Y x S (σ ∘ n.mirror d) =
    ∏ i, R ((Fintype.equivFin (S ⊕ S)).symm i)
  rw [Equiv.prod_comp, Fintype.prod_sum_type]
  unfold group
  rw [Finset.prod_subtype S (p := fun i => i ∈ S) (fun _ => .rfl),
    Finset.prod_subtype S (p := fun i => i ∈ S) (fun _ => .rfl)]
  simp only [mirror_translate]
  rfl

/-- The bound is needed only for the readings of each group and its mirror.
All the positions in the doubled family stay bounded and mutually apart. -/
def SquareBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℕ → Spacing)
    (X : ℕ → Fin m → Observable) : Prop :=
  ∀ C ρ : ℝ, 0 ≤ C → 0 < ρ → ∀ S : Finset (Fin m), ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ k in atTop, ∀ y : Fin (Fintype.card (S ⊕ S)) → Site,
      Enclosed C ρ (position (a k) ∘ y) →
      ∀ n : Normal, productWord ν (pack (doubledReading n (X k) S)) y ≤ M

/-- A shrinking support radius and bounds on the separated doubled products
suffice for uniform interpolation in every direction. -/
theorem SquareBound.cutFamily (hb : SquareBound ν a X)
    (hν : IsReflectionPositiveState ν.toMeasure) (ha : Vanishing a)
    (hX : ∀ k i, IsBoundedObservable (X k i))
    {r : ℕ → ℕ} (hr : Tendsto (fun k => (a k).val * (r k : ℝ)) atTop (𝓝 0))
    (hs : ∀ k i, DependsOn (X k i) (box (r k) : Set Site)) :
    Chart.CutFamily a (fun k => productWord ν (X k)) := by
  intro L hL hi δ hδ
  obtain ⟨C, ρ, hC, hρ, he⟩ := exists_enclosed hL hi
  choose M hM hbound using hb (3 * C + δ) (min ρ (δ / 8)) (by positivity)
    (lt_min hρ (by positivity))
  refine ⟨δ / 16, ∑ S, M S, by positivity, Finset.sum_nonneg (fun S _ => hM S), ?_⟩
  have hm : ∀ᶠ k in atTop, 16 * (a k).val ≤ δ := by
    exact (Filter.Tendsto.const_mul 16 ha).eventually_le_const
      (by simpa using hδ : (16 : ℝ) * 0 < δ)
  have ht : ∀ᶠ k in atTop, 16 * (a k).val * (r k : ℝ) ≤ δ := by
    simp only [mul_assoc]
    exact (hr.const_mul 16).eventually_le_const (by simpa using hδ)
  filter_upwards [hm, ht, eventually_all.mpr hbound] with k hk hkr hbk x hx n S hgap
  obtain ⟨d, p, h⟩ := levels hk hgap
  obtain ⟨hhi, hlo⟩ := h.enclosed hδ hC (he _ hx)
  have bound (T : Finset (Fin m)) (e : ℤ)
      (hy : Enclosed (3 * C + δ) (min ρ (δ / 8)) (position (a k) ∘ doubled n e x T)) :
      reflect n ν.toMeasure e (group (X k) x T) (group (X k) x T) ≤ ∑ U, M U := by
    rw [reflect_group]
    refine (hbk T _ ?_ n).trans
      (Finset.single_le_sum (f := M) (fun U _ => hM U) (Finset.mem_univ T))
    exact hy.comp (Fintype.equivFin (T ⊕ T)).symm.injective
  exact h.cutDisk hkr hν (hX k) (hs k) (bound S d hhi) (bound Sᶜ _ hlo)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
