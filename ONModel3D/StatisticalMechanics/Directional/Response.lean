module

public import ONModel3D.StatisticalMechanics.Directional.Path
public import ONModel3D.StatisticalMechanics.Directional.Marginal

/-! Path sums conditional on the current site's letter. Across an edge
the two endpoint letters are sampled separately, using one and the
same letter for both edges incident to an interior vertex.
See ising-ii/random.md, lines 53–58 and 110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

variable {A : Type} [Fintype A] {U B : Finset Site} {i j : Site} {n : ℕ}
    (p : Site → A → ℝ) (K : A → A → ℝ) (y : Site)

def route (n : ℕ) (U : Finset Site) (i : Site) (z : Site → A) : ℝ :=
  path (fun a b => K (z a) (z b)) y n U i

omit [Fintype A] in
theorem route_depends (n : ℕ) (U : Finset Site) (i : Site) :
    DependsOn (route K y n U i) (U : Set Site) := by
  induction n generalizing U i with
  | zero =>
    intro z z' _
    simp only [route,path]
  | succ n ih =>
    intro z z' hz
    simp only [route,path]
    split
    · rename_i hi
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hz i hi,hz j (mem_around.mp hj).1]
      exact congrArg (_ * ·) (ih (U.erase i) j (fun k hk => hz k (Finset.mem_of_mem_erase hk)))
    · rfl

def response (n : ℕ) (U : Finset Site) (i : Site) (z : Site → A) (a : A) : ℝ :=
  avg p (U.erase i) (Function.update z i a) (route K y n U i)

private theorem response_congr (n : ℕ) (U : Finset Site) (i : Site) (z z' : Site → A) (a : A) :
    response p K y n U i z a = response p K y n U i z' a := by
  refine Finset.sum_congr rfl fun v _ => ?_
  refine congrArg (_ * ·) (route_depends K y n U i ?_)
  intro j hj
  by_cases h : j = i
  · subst j
    simp [fill]
  · simp only [fill,dite_eq_left (Finset.mem_erase.mpr ⟨h,show j ∈ U from hj⟩)]

private theorem one_step (hj : j ∈ around U i) (n : ℕ) (z : Site → A) (a : A) :
    avg p (U.erase i) (Function.update z i a)
      (fun v => K (v i) (v j) * route K y n (U.erase i) j v) =
      ∑ b, p j b * K a b * response p K y n (U.erase i) j z b := by
  rw [avg_erase p (mem_erase_of_around hj)]
  have hne := (Finset.mem_erase.mp (mem_erase_of_around hj)).1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, response_congr p K y n _ j z (Function.update z i a) b]
  congr 1
  rw [response, avg, avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hi : i ∉ (U.erase i).erase j := fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
  rw [mul_left_comm]
  simp [fill,hi,Ne.symm hne]

theorem response_step (hi : i ∈ U) (n : ℕ) (z : Site → A) (a : A) :
    response p K y (n+1) U i z a =
      ∑ j ∈ around U i, ∑ b, p j b * K a b * response p K y n (U.erase i) j z b := by
  have he : route K y (n+1) U i = fun v => ∑ j ∈ around U i,
      K (v i) (v j) * route K y n (U.erase i) j v := funext fun _ => path_step hi
  rw [response,he,avg_sum p _ _ _ (fun j v => K (v i) (v j) * route K y n (U.erase i) j v)]
  exact Finset.sum_congr rfl fun j hj => one_step p K y hj n z a

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
