module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wire.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusDLR
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Action

/-! The wall field lies wholly inside the updated chart. The bulk
field splits into the box sum and a fixed exterior contribution. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Slice

open PhaseDiagram
open LeeYang (bias)
open FixedCenter.Large.Response (tilt)
open QuantumFieldTheory.SpinField.Critical.Activation (total)
open Wire (wall face)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [DecidableEq T] {p : Site →+ T} {r : ℕ}

theorem image_eq (hi : Set.InjOn p (box r : Set Site)) :
    (wall r).image p = (face r).map (patchEmbedding p (box r) hi) := by
  ext t
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
  · intro ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_image.mpr ⟨x.val,Finset.mem_filter.mpr
      ⟨x.property,(Finset.mem_filter.mp hx).2⟩,rfl⟩

variable [Fintype T]

omit [AddCommGroup T] in
private theorem split_total {I : Type} [Fintype I] (j : Fin N) (e : I ↪ T)
    (σ : T → Spin N) (η : I → Spin N) :
    total j (overwrite e σ η) =
      (∑ t ∈ Finset.univ \ Finset.univ.map e, (σ t).val j) + ∑ i, (η i).val j := by
  rw [total, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro t ht
    have ho : t ∉ Set.range e := by
      rintro ⟨i,rfl⟩
      exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [overwrite_outside _ _ _ ho]
  · intro i _
    rw [overwrite_at]

theorem factor (β : ℝ) (j : Fin N) (h b : ℝ)
    (hp : Set.InjOn p (neighborhood (box r) : Set Site)) (σ : T → Spin N) :
    let e := patchEmbedding p (box r) (hp.mono (subset_neighborhood _))
    ∃ c : ℝ, 0 < c ∧ ∀ η : Pattern N (box r),
      Real.exp (ShortArm.Wall.add (tilt β p j h) j ((wall r).image p) b (overwrite e σ η)) =
        Real.exp (h * ∑ i, (η i).val j) *
          weight β (box r) (fun x => (extendPeriod p σ x).val) η *
          Real.exp (∑ i ∈ face r, b * bias i j η) * c := by
  intro e
  obtain ⟨c,hc⟩ := factor_torusWeight β hp σ
  have hc0 : 0 < c := by
    have h0 : 0 < torusWeight β p (overwrite e σ (σ ∘ e)) := Real.exp_pos _
    rw [hc] at h0
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h0
  refine ⟨c * Real.exp (h * ∑ t ∈ Finset.univ \ Finset.univ.map e, (σ t).val j),
    mul_pos hc0 (Real.exp_pos _), fun η => ?_⟩
  have hw : (∑ t ∈ (wall r).image p, b * bias t j (overwrite e σ η)) =
      ∑ i ∈ face r, b * bias i j η := by
    rw [image_eq (hp.mono (subset_neighborhood _)), Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => by simp only [bias,e,overwrite_at]
  have ht : Real.exp (FixedCenter.Large.action β p (overwrite e σ η)) =
      weight β (box r) (fun x => (extendPeriod p σ x).val) η * c := hc η
  rw [ShortArm.Wall.add, hw, tilt, split_total, mul_add, Real.exp_add, Real.exp_add,
    Real.exp_add, ht]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Slice
