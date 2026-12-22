module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Regular

/-! Move a separated group on a face diagonal. A sufficiently small motion separates a selected equal projection and does not create any new equal projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {ι : Type} {f : Filter α}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : α → ℕ} {X Y : ι → Point 2}
    {x y z : α → ι → Site} {s t δ C η : ℝ} {i : ι} {j k : Fin 3}

variable [Fintype ι]

abbrev PairIndex (ι : Type) := ι × ι × Fin 3

open scoped Classical in
def equalities (X : ι → Point 2) : Finset (PairIndex ι) :=
  Finset.univ.filter fun p => X p.1 p.2.2 = X p.2.1 p.2.2

theorem mem_equalities {a b : ι} : (a,b,j) ∈ equalities X ↔ X a j = X b j := by
  simp [equalities]

theorem monotone_equalities (X : ι → Point 2) (p : Projection)
    (P : ι → Prop) [DecidablePred P] :
    ∀ᶠ s in 𝓝[>] (0:ℝ), equalities (displaced p P (-s) X) ⊆ equalities X := by
  let Y := fun s : ℝ => displaced p P (-s) X
  have ht (i : ι) (j : Fin 3) : Tendsto (fun s => Y s i j) (𝓝[>] (0:ℝ)) (𝓝 (X i j)) := by
    by_cases he : P i
    · simpa only [Y,displaced,ite_eq_left he] using
        (tendsto_const_nhds (x := X i j) (f := 𝓝[>] (0:ℝ)))
    have h₁ := (((show Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).neg).mul_const
        (latticePoint 1 p.n.v j)).add_const (X i j)
    simpa only [Y,displaced,ite_eq_right he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      id_eq,neg_zero,zero_mul,zero_add] using h₁
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ a b j, Y s a j = Y s b j → X a j = X b j := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun j => ?_
    by_cases he : X a j = X b j
    · exact Eventually.of_forall fun _ _ => he
    exact (((ht a j).sub (ht b j)).eventually_ne (sub_ne_zero.mpr he)).mono fun _ h h' =>
      (h (sub_eq_zero.mpr h')).elim
  filter_upwards [hu] with s hs
  rintro ⟨a,b,j⟩ h
  exact mem_equalities.mpr (hs a b j (mem_equalities.mp h))

theorem injective_of_subset (hi : Function.Injective X) (he : equalities Y ⊆ equalities X) :
    Function.Injective Y := by
  intro a b hab
  exact hi (funext fun j => mem_equalities.mp
    (he (mem_equalities.mpr (congrFun hab j))))

theorem reduce (hi : Function.Injective X) (hr : ¬ Regular X) :
    ∃ (p : Projection) (P : ι → Prop) (_d : DecidablePred P) (u : ℝ), Cuts p P u X 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), Function.Injective (displaced p P (-s) X) ∧
        (equalities (displaced p P (-s) X)).card < (equalities X).card := by
  unfold Regular Function.Injective at hr
  push Not at hr
  obtain ⟨j,a,b,he,hab⟩ := hr
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (hi.ne hab)
  have hjk : j ≠ k := by rintro rfl; exact hk he
  let p := diagonal hjk
  have hn : p.height (X a) ≠ p.height (X b) := by
    simp only [p,diagonal,he,ne_eq,add_right_inj]
    exact hk
  have hs (a b : ι) (he : X a j = X b j) (hl : p.height (X a) < p.height (X b)) :
      ∃ (P : ι → Prop) (_d : DecidablePred P) (u : ℝ), Cuts p P u X 0 ∧
        ∀ᶠ s in 𝓝[>] (0:ℝ), Function.Injective (displaced p P (-s) X) ∧
          (equalities (displaced p P (-s) X)).card < (equalities X).card := by
    let P := fun i => p.height (X a) < p.height (X i)
    obtain ⟨u,hu⟩ := level_lt p X a
    refine ⟨P,fun i => inferInstanceAs (Decidable (p.height (X a) < p.height (X i))),u,hu,?_⟩
    filter_upwards [monotone_equalities X p P,self_mem_nhdsWithin] with s hm ht
    refine ⟨injective_of_subset hi hm,Finset.card_lt_card ⟨hm,?_⟩⟩
    intro h
    have hx := mem_equalities.mp (h (mem_equalities.mpr he))
    have hd : latticePoint 1 p.n.v j = 1 := by simp [p,diagonal,latticePoint,hjk]
    simp only [displaced,P,lt_self_iff_false,ite_false,ite_eq_left hl,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,hd,mul_one,he] at hx
    linarith only [hx,show 0 < s from ht]
  exact ⟨p,hn.lt_or_gt.elim (hs a b he) (hs b a he.symm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial
end
