module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Piecewise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Control

/-! Turn a finite list of face scores selected by the remote
report into a partition of unity on the face. Independently
sample all binary answers before reading the report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score

open Filter MeasureTheory Critical Uniqueness
open Wall (Pair vacuum rim)
open Wall.Separation (fieldMeasure Decision Annulus Clear)
open Wall.Separation.Patch
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t : ℝ}
    {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {g : Sheet h l j t I}
    {L B D H J T R : ι → Set Site} {ρ η : ι → Measure (SpinConfiguration 2)}
    {X Y Z : ι → Reading} {ε a b : ℝ}

variable {α : Type} [Fintype α]

def branch (x : ℝ) (b : Bool) := if b then x else 1-x

theorem whole (x : α → ℝ) : ∑ z : α → Bool, ∏ i, branch (x i) (z i) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : α => Bool) (fun i e => branch (x i) e)]
  simp [branch]

theorem marginal (x : α → ℝ) (j : α) :
    ∑ z : α → Bool, (∏ i, branch (x i) (z i)) * (if z j then 1 else 0) = x j := by
  let q (i : α) (e : Bool) : ℝ := if j = i then (if e then 1 else 0) else 1
  let f (i : α) (e : Bool) := branch (x i) e * q i e
  have h (i : α) : ∑ e, f i e = if j = i then x i else 1 := by
    by_cases hj : j = i <;> simp [f,q,branch,hj]
  have hh := Fintype.prod_sum (κ := fun _ : α => Bool) f
  simp_rw [h] at hh
  rw [Fintype.prod_ite_eq] at hh
  refine Eq.trans ?_ hh.symm
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold f q
  rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq]

def answer (F : Decision I) (b : Bool) : Decision I where
  count := F.count
  label := F.label
  score := ⟨fun z => branch (F.score z) b,by
    cases b
    · exact continuous_const.sub F.score.continuous
    exact F.score.continuous⟩
  range z := by
    cases b
    · exact ⟨sub_nonneg.mpr (F.range z).2,sub_le_self _ (F.range z).1⟩
    exact F.range z

omit [Fintype α] in
theorem multiply (F : α → Decision I) (s : Finset α) :
    ∃ G : Decision I, ∀ y : I → ℝ, G.read y = ∏ i ∈ s, (F i).read y := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨0,Fin.elim0,1,fun _ => ⟨zero_le_one,le_rfl⟩⟩,fun y => ?_⟩
    rw [Finset.prod_empty]
    rfl
  | @insert i s h ih =>
    obtain ⟨G,hG⟩ := ih
    exact ⟨product (F i) G,fun y => by rw [read_product,hG,Finset.prod_insert h]⟩

def Coordinates (g : Sheet h l j t I) (B : ι → Set Site) (Z : ι → Reading) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (F : β → Decision I) (Y : β → ι → Reading),
    (∀ b i, Valid (Y b i)) ∧
    (∀ᶠ i in l, ∀ b, DependsOn (Y b i) (B i)) ∧
    (∀ i σ, ∑ b, g.score (F b) i σ = 1) ∧
    (∀ i σ, ∑ b, g.score (F b) i σ * Y b i σ = Z i σ)

theorem coordinates (hp : Piecewise h l j g B Z) : Coordinates g B Z := by
  cases hp with
  | @mk α _ _ _ q F hq hb =>
    choose G hG using fun z : α → Bool => multiply (fun i => answer (F i) (z i)) Finset.univ
    let Y (z : α → Bool) (i : ι) (σ : SpinConfiguration 2) : ℝ :=
      if z (q i σ) then 1 else 0
    have hs (z : α → Bool) (i) (σ) :
        g.score (G z) i σ = ∏ b, branch (g.score (F b) i σ) (z b) := hG z _
    refine ⟨_,inferInstance,G,Y,?_,?_,?_,?_⟩
    · intro z i
      have ht : Measurable (fun a => if z a then (1:ℝ) else 0) := measurable_of_countable _
      refine ⟨ht.comp (hq i),fun σ => ?_⟩
      unfold Y
      split <;> simp
    · filter_upwards [hb] with i hi z σ τ hστ
      unfold Y
      rw [hi hστ]
    · intro i σ
      simp_rw [hs]
      exact whole _
    intro i σ
    simp_rw [hs]
    exact marginal (fun b => g.score (F b) i σ) (q i σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score
end
