module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Union

/-! The price of the selected rows at one time. This only tests the shelf of the current
record, never one of its children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Endpoint Report
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m r : ℕ} {A s w Y τ γ C c v d e : ℝ} {I : Type} [Fintype I]

variable {P : Protocol ↥(slab s w R) K} {step : ↥(slab s w R) × Fin m ≃ Fin K}
  {𝒯 : Test i j ν R L J A P I}

open Ladder (Walk)
open Ladder.Walk (Entry)
open Joint (Fence roof Mark)

variable {D u : ℝ} {t : ℤ} {k : ℕ}

/-- The scalar consequence of a test, before summing over the possible tests. -/
def Paid (𝒯 : Test i j ν R L J A P I) (D v : ℝ) (t : ℤ) (u : ℝ)
    (k : ℕ) (f : Entry ↥(slab s w R) → ℝ) : Prop :=
  ∀ (b : I) (r : ℕ), 𝒯.order b = r → (𝒯.start b).val ≤ k → k ≤ (𝒯.stop b).val →
    ∀ z : Fin r,
      (∑ x : {x : Fin r → ↥(slab s w R) // Group A R (𝒯.mirror b) x ∧
          x z ∈ band _ t u R}, (groupHeight A L R v x.val * f ⟨r,x.val⟩)^2) ≤ roof D r u

omit [Fintype I] in
theorem paid {g : ℕ → Record K → SpinConfiguration N → ℝ}
    {h : Keeping P (signal i j _) 𝒯.pass g} {hq : Regular (signal i j _) ν.toMeasure}
    {ξ : Record K} {F : SpinConfiguration N → ℝ}
    (hQ : ∀ x, Walk.Tame ν.toMeasure (scaled i j ν R (slab s w R) x))
    (hF : Walk.Tame ν.toMeasure F) (hf : ∀ ω, |F ω| ≤ 1)
    (hm : (h.walk hq).mass k ξ ≠ 0) (hs : Fence 𝒯 h hq D v k ξ)
    (hu : 1/R ≤ u) (hu' : u ≤ 1) :
    Paid 𝒯 D v t u k ((h.walk hq).single (scaled i j ν R _) F k ξ) := by
  intro b r hr hl hk z
  subst r
  exact sheltered hQ hF hf hm (hs b z t u hu hu')
    (hk.trans_lt (𝒯.stop b).isLt) hl hk (le_min le_rfl (hk.trans (Nat.le_succ _)))

theorem row_le {y : ℝ} {U : Option (Set ↥(slab s w R))}
    {f : Entry ↥(slab s w R) → ℝ} (hv : 0 < v) (hy : v ≤ y) (hw : w ≤ 1)
    (hu : 0 < u) (hU : Within U t u R) (hL : 1 ≤ L) (hc : Joint.Cover 𝒯 d e)
    (hp : Paid 𝒯 D v t u k f) (a : Index 𝒯 m) (hl : lo 𝒯 a ≤ k) (hh : k ≤ hi 𝒯 a) :
    (∑ x : Fin a.1.val → ↥(slab s w R),
      if (⟨a.1.val,x⟩ : Entry _) ∈ select 𝒯 a ∧ Marked U x then
        square A L R (fun x : ↥(slab s w R) => (x.val 0).toNat) y x * f ⟨a.1.val,x⟩ ^ 2
        else 0) ≤ charge 𝒯 d D u a := by
  let r := a.1.val
  let E := (tests 𝒯 r).filter (usable 𝒯 a)
  obtain ⟨hr,hr'⟩ := mem_Icc.mp a.1.property
  have hz : 0 < r := hL.trans hr
  let z : Fin r := ⟨0,hz⟩
  let G (b : I) (x : Fin r → ↥(slab s w R)) := Group A R (𝒯.mirror b) x ∧ x z ∈ band _ t u R
  have hβ : 0 ≤ roof D r u := (Joint.roof_pos _ hz hu).le
  have he : (E.card:ℝ) ≤ (r:ℝ)^d := (Nat.cast_le.mpr (card_filter_le _ _)).trans
    (hc.count r hr hr')
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hβ)
  refine sum_cover E (fun x => (⟨r,x⟩ : Entry _) ∈ select 𝒯 a ∧ Marked U x) G _ (fun x => (groupHeight A L R v x * f ⟨r,x⟩)^2)
    (fun x => sq_nonneg _) (fun x => height_le x hv hy _) (fun x hx => ?_) (fun b hb => ?_)
  · obtain ⟨⟨_,b,hb,hg⟩,hx⟩ := hx
    exact ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb.1⟩,hb⟩,hg,within_first hw hz hU hx⟩
  · have hb' := (mem_filter.mp hb).2
    refine le_trans (le_of_eq ?_) (hp b r hb'.1 (hb'.2.1.trans hl) (hh.trans hb'.2.2) z)
    congr!

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
