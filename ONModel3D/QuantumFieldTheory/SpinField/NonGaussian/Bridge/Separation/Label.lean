module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Series
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Cut

/-! Keep an exponential majorant for all local label multiplicities.
The two legs of the exterior dipole do not enter the majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY XY.Current Arm

variable {β : ℝ} [IsBoundaryPhase β] {L : Finset LatticeBond}

def sites (L : Finset LatticeBond) : Finset Site := L.image Prod.fst ∪ L.image target

def copies (m : Counts L) : ℕ := ∑ a, m a

def major (m : Counts L) : ℝ := Real.exp (2 * (copies m : ℝ))

theorem major_one (m : Counts L) : 1 ≤ major m := Real.one_le_exp (by positivity)

theorem major_pos (m : Counts L) : 0 < major m := Real.exp_pos _

theorem copies_le (m : Counts L) : (copies m:ℝ) * copies m ≤ major m := by
  have h : (copies m:ℝ) ≤ Real.exp (copies m) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [major,two_mul,Real.exp_add]
  exact mul_self_le_mul_self (by positivity) h

theorem major_add (u m : Counts L) : major (u+m) = major u * major m := by
  simp only [major,copies,Pi.add_apply,Finset.sum_add_distrib,Nat.cast_add,mul_add,Real.exp_add]

omit [IsBoundaryPhase β] in
theorem summable_major (L : Finset LatticeBond) :
    Summable (fun m : Counts L => factor β m * major m) := by
  refine (summable_weight (rate (bias (half β L) (fun _ => 2)))).congr fun m => ?_
  rw [weight_bias,exponent_eq,major,copies,Nat.cast_sum,← Finset.sum_mul,
    mul_comm (∑ _, _),mul_comm (Real.exp _)]
  rfl

theorem sector_add (u m : Counts L) : sector L (u+m) = sector L u * sector L m :=
  monomial_mul _ _ _

private theorem ends (a : Arrow ↥L) :
    ∃ x ∈ sites L, ∃ y ∈ sites L, direction (bond L) a = evaluation x / evaluation y := by
  have hx : a.1.val.1 ∈ sites L := Finset.mem_union_left _ (Finset.mem_image_of_mem _ a.1.property)
  have hy : target a.1.val ∈ sites L := Finset.mem_union_right _ (Finset.mem_image_of_mem _ a.1.property)
  unfold direction
  split
  · exact ⟨_,hx,_,hy,rfl⟩
  · exact ⟨_,hy,_,hx,inv_div _ _⟩

private theorem labels_pow (x : Site) (n : ℕ) :
    labels (List.replicate n x) = evaluation x ^ n := by
  induction n <;> simp_all [List.replicate_succ,pow_succ']

theorem sector_labels (m : Counts L) :
    ∃ P N : List Site, sector L m = labels P / labels N ∧
      P.length = copies m ∧ N.length = copies m ∧
      (∀ z ∈ P, z ∈ sites L) ∧ ∀ z ∈ N, z ∈ sites L := by
  suffices ∀ s : Finset (Arrow ↥L), ∃ P N : List Site,
      (∏ a ∈ s, direction (bond L) a ^ m a) = labels P / labels N ∧
      P.length = ∑ a ∈ s, m a ∧ N.length = ∑ a ∈ s, m a ∧
      (∀ z ∈ P, z ∈ sites L) ∧ ∀ z ∈ N, z ∈ sites L from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[],[],by simp⟩
  | @insert a s ha ih =>
    obtain ⟨P,N,he,hP,hN,hp,hn⟩ := ih
    obtain ⟨x,hx,y,hy,hxy⟩ := ends a
    refine ⟨List.replicate (m a) x ++ P,List.replicate (m a) y ++ N,?_,?_,?_,?_,?_⟩
    · rw [Finset.prod_insert ha,he,hxy,div_pow,Dipole.Label.labels_append,
        Dipole.Label.labels_append,labels_pow,labels_pow,div_mul_div_comm]
    · simp [Finset.sum_insert ha,hP]
    · simp [Finset.sum_insert ha,hN]
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact (List.mem_replicate.mp hz).2.symm ▸ hx
      · exact hp z hz
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact (List.mem_replicate.mp hz).2.symm ▸ hy
      · exact hn z hz

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem sector_cluster (hν : IsFreeBoundaryState β ν) (L : Finset LatticeBond) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m : Counts L) (x y : Site),
      |Dipole.corr ν (sector L m * (evaluation x / evaluation y)) -
        Dipole.corr ν (sector L m) * twoPoint ν (y-x)| ≤
          A * major m * twoPoint ν x * twoPoint ν y := by
  obtain ⟨C,hC,h⟩ := uniform_translation hν (sites L)
  refine ⟨C^2,by positivity,fun m x y => ?_⟩
  obtain ⟨P,N,he,hP,hN,hp,hn⟩ := sector_labels m
  refine (cluster hν h he hp hn x y).trans ?_
  rw [hP,hN,mul_comm (C^2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (copies_le m) (sq_nonneg C))
      (Threshold.twoPoint_nonneg hν _)) (Threshold.twoPoint_nonneg hν _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
