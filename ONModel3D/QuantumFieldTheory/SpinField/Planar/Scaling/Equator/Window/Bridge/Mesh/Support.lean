module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Word

/-! Each stay is integrated over an open interval. Hence the sites at
which the terminal radius has decreased are exactly the sites of the
ordinary spatial word, including both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory Finset
open NonGaussian.Bridge NonGaussian.Bridge.Chain
open scoped ENNReal

variable {I E : Type}

variable [DecidableEq I] in

theorem integrate_support (w : List I) (q : I → ℝ) {F H : Reading I}
    (he : ∀ r : I → ℝ, r ≤ q → (∀ i, r i < q i ↔ i ∈ w) → F r = H r) :
    integrate w F q = integrate w H q := by
  induction w generalizing q with
  | nil => exact he q le_rfl (by simp)
  | cons i w ih =>
    rw [integrate,integrate,primitive,primitive]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ih _ fun r hr h => ?_
    have hu : r i < q i := by
      have hi := hr i
      rw [Function.update_self] at hi
      exact hi.trans_lt hs.2
    refine he r (fun j => ?_) (fun j => ?_)
    · by_cases hj : j = i
      · exact hj.symm ▸ hu.le
      simpa only [Function.update_of_ne hj] using hr j
    by_cases hj : j = i
    · simp [hj,hu]
    simpa only [Function.update_of_ne hj,List.mem_cons,hj,false_or] using h j

variable [Fintype I] [Fintype E]

def visited (r : I → ℝ) : Finset I := univ.filter (fun i => r i < 1)

@[simp] theorem mem_visited (r : I → ℝ) (i : I) : i ∈ visited r ↔ r i < 1 := by
  simp [visited]

theorem measurable_visited (S : Set (Finset I)) : MeasurableSet {r : I → ℝ | visited r ∈ S} := by
  have hm (s : Finset I) : MeasurableSet {r : I → ℝ | visited r = s} := by
    have he : {r : I → ℝ | visited r = s} = ⋂ i, {r : I → ℝ | r i < 1 ↔ i ∈ s} := by
      ext r
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.ext_iff,mem_visited]
    rw [he]
    refine MeasurableSet.iInter fun i => ?_
    have h : MeasurableSet {r : I → ℝ | r i < 1} :=
      measurableSet_lt (measurable_pi_apply i) measurable_const
    by_cases hi : i ∈ s
    · simpa only [hi,iff_true] using h
    simpa only [hi,iff_false,Set.compl_ofPred] using h.compl
  have he : {r : I → ℝ | visited r ∈ S} = ⋃ s ∈ S, {r : I → ℝ | visited r = s} := by
    ext r
    simp
  rw [he]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => hm s

variable [DecidableEq I] (g : Graph I E) (a b : I)

theorem read_support (w : List I) {F H : Reading I} (hf : Measurable F) (hh : Measurable H)
    (he : ∀ r : I → ℝ, visited r = w.toFinset → F r = H r) :
    Marked.read g 1 a b F w = Marked.read g 1 a b H w := by
  apply (ENNReal.mul_right_inj (Z_pos g 1).ne' (Z_top g 1)).mp
  rw [← bare_word g hf,← bare_word g hh]
  refine congrArg (_ * ·) (integrate_support w 1 fun r _ hr => ?_)
  have hw : visited r = w.toFinset := by
    ext i
    rw [mem_visited,List.mem_toFinset]
    exact hr i
  simp only [Pi.mul_apply,he r hw]

/-- An event determined by the set of visited sites has exactly the
same mass in the spatial expansion and under the marked bridge. -/
theorem law_support (S : Set (Finset I)) :
    (∑' w, {w : List I | w.toFinset ∈ S}.indicator (ordinary g 1 a b) w) =
      Marked.law g 1 a b {h | visited (h 0) ∈ S} := by
  let A := {r : I → ℝ | visited r ∈ S}
  have hA := measurable_visited S
  have h := Marked.law_total g 1 a b (f := A.indicator (fun _ => 1))
    (measurable_const.indicator hA)
  have he : (fun h : History I => A.indicator (fun _ => (1:ℝ≥0∞)) (h 0)) =
      {h : History I | visited (h 0) ∈ S}.indicator (fun _ => 1) := rfl
  have hm : MeasurableSet {h : History I | visited (h 0) ∈ S} :=
    hA.preimage (measurable_pi_apply 0)
  rw [he,lintegral_indicator hm,setLIntegral_one] at h
  refine Eq.trans ?_ h
  unfold Marked.total
  refine tsum_congr fun w => ?_
  by_cases hw : w.toFinset ∈ S
  · rw [Set.indicator_of_mem (show w ∈ {w : List I | w.toFinset ∈ S} from hw),
      ← Marked.read_one]
    refine read_support g a b w measurable_const (measurable_const.indicator hA)
      fun r hr => (Set.indicator_of_mem ?_ _).symm
    exact show visited r ∈ S by rwa [hr]
  rw [Set.indicator_of_notMem (show w ∉ {w : List I | w.toFinset ∈ S} from hw)]
  have hz : Marked.read g 1 a b (fun _ => 0) w = 0 := by
    apply (ENNReal.mul_right_inj (Z_pos g 1).ne' (Z_top g 1)).mp
    rw [← bare_word g (F := fun _ => 0) measurable_const,mul_zero]
    have he : Z g * (fun _ => 0) = fun r => 0 * Z g r := by ext; simp
    rw [he,integrate_smul _ (measurable_Z _),zero_mul,mul_zero]
  rw [← hz]
  refine read_support g a b w measurable_const (measurable_const.indicator hA)
    fun r hr => (Set.indicator_of_notMem ?_ _).symm
  exact show visited r ∉ S by rwa [hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
end
