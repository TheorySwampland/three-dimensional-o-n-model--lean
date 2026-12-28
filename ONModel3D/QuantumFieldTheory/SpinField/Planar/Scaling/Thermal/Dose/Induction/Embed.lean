module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Local

/-! Use the single-box estimates on a purely thermal set. The two
extra magnetic labels never enter the set inserted in this box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Critical QFTInfra.Foundation Cumulant Forest Finset MeasureTheory Prediction Stress.Fixed
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {M R K k m : ℕ} {a H U : ℝ}
  {x : I → LatticeBond} {A : Finset I} {z : I}

def embed (I : Type) [Fintype I] : I ↪ Label (Fintype.card I) :=
  (Fintype.equivFin I).toEmbedding.trans Function.Embedding.inl

def extend (x : I → LatticeBond) : Label (Fintype.card I) → LatticeBond :=
  Sum.elim (x ∘ (Fintype.equivFin I).symm) (fun _ => (0,0))

omit [DecidableEq I] in
theorem extend_embed (x : I → LatticeBond) : extend x ∘ embed I = x := by
  funext i
  simp [extend,embed]

theorem group_embed (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : ℕ → ℝ) (M R K : ℕ) (x : I → LatticeBond) (A : Finset I) :
    group ν T M R K (extend x) false 0 (A.map (embed I)) = corrected ν T M R K x A := by
  have hh (i) (hi : i ∈ A.map (embed I)) : heat i := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rfl
  funext σ
  rw [group, filter_true_of_mem hh, prod_eq_one (fun i hi => ite_eq_left (hh i hi)),
    mul_one, corrected_map,extend_embed]

theorem thermal_local (h : Local ν T M R K k a H) (hA : A.card ≤ K) (hz : z ∈ A)
    (hm : k ≤ m) (hd : ∀ i ∈ A, ∀ j ∈ A, (k : ℝ) * gap (x i) (x j) ≤ m) :
    ∃ t : Cumulant.Tree I, t.Fits A ∧
      prediction (observe (x z).1 (corrected ν T M R K x A)) m ≤
        H * t.product R a x A * mark R a m := by
  have : Nonempty I := ⟨z⟩
  have he (i) : extend x (embed I i) = x i := congrFun (extend_embed x) i
  have hp := h (extend x) false 0 (A.map (embed I)) (by simpa using hA)
    (embed I z) (mem_map_of_mem _ hz) m hm (by
      intro i hi j hj
      obtain ⟨i,ha,rfl⟩ := mem_map.mp hi
      obtain ⟨j,hb,rfl⟩ := mem_map.mp hj
      rw [he,he]
      exact hd _ ha _ hb)
  rw [group_embed,he] at hp
  let P := fun b => prediction (observe (x z).1 (corrected ν T M R K x A)) m ≤
    H * b * mark R a m
  simpa only [extend_embed,P] using (tree_map (embed I) (extend x) A R a P).mp hp

theorem thermal_single (h : Single ν T M R K a U) (x : I → LatticeBond) (i : I)
    (σ : SpinConfiguration 2) : |corrected ν T M R K x {i} σ| ≤ U * mark R a 1 := by
  rw [← group_embed, map_singleton]
  exact h _ _ _ _ _

theorem thermal_depends (h : ∀ i ∈ A, gap (x i) (x z) ≤ m) :
    DependsOn (observe (x z).1 (corrected ν T M R K x A))
      (box m : Set Site) := by
  have he (i) : extend x (embed I i) = x i := congrFun (extend_embed x) i
  have hp := observe_depends (ν := ν) (T := T) (M := M) (R := R) (K := K)
    (A := A.map (embed I)) (x := extend x) (z := embed I z) (m := m) false 0 (by
      intro i hi
      obtain ⟨i,ha,rfl⟩ := mem_map.mp hi
      rw [he,he]
      exact h i ha)
  rwa [group_embed,he] at hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
