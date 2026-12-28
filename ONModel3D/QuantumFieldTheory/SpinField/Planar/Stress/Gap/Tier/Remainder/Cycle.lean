module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Label

/-! # Cyclic transport of the real rotation-weight argument

The third-axis ladder can be applied to any of the three axes by
cyclic relabeling. Cyclic permutations preserve the signs in the
rotation bracket. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open Grading (Action Form)

namespace Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E}

def cycle : Fin 3 → Equiv.Perm (Fin 3) :=
  ![(Equiv.swap 1 2).trans (Equiv.swap 0 1),
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.refl _]

def relabel (A : Action E) (i : Fin 3) : Action E :=
  ⟨A.D, A.P ∘ cycle i, A.K ∘ cycle i, A.T ∘ cycle i⟩

theorem last_axis (A : Action E) (i : Fin 3) : (relabel A i).T 2 = A.T i := by
  fin_cases i <;> rfl

theorem bracket_axis (A : Action E) (i j k : Fin 3) :
    (relabel A i).M j k = A.M (cycle i j) (cycle i k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem law (h : A.Law) (i : Fin 3) : (relabel A i).Law := by
  refine ⟨fun j => h.dp (cycle i j), fun j => h.dk (cycle i j),
    fun j => h.dt (cycle i j), ?_, fun j k => h.kk (cycle i j) (cycle i k),
    ?_, ?_, ?_⟩
  · intro j k x
    rw [bracket_axis]
    simpa only [Equiv.apply_eq_iff_eq] using! h.kp (cycle i j) (cycle i k) x
  · intro j k l x
    rw [bracket_axis]
    simpa only [Equiv.apply_eq_iff_eq] using! h.mp (cycle i j) (cycle i k) (cycle i l) x
  · intro j k l x
    rw [bracket_axis]
    simpa only [Equiv.apply_eq_iff_eq] using! h.rotateK (cycle i j) (cycle i k) (cycle i l) x
  · intro j k x
    rw [bracket_axis]
    exact h.bracket (cycle i j) (cycle i k) x

theorem radial (hb : A.Radial B) (i : Fin 3) : (relabel A i).Radial B :=
  ⟨hb.toPositive,fun j => hb.adj (cycle i j)⟩

theorem casimir (A : Action E) (i : Fin 3) (x : E) :
    (relabel A i).casimir x = A.casimir x :=
  congrArg Neg.neg (Equiv.sum_comp (cycle i) (fun j => A.T j (A.T j x)))


variable {V : Submodule ℝ E}
    {D : Module.End ℝ E} {β : ℝ} {x : E}

theorem annihilate (hb : A.Radial B) (h : A.Law) [FiniteDimensional ℝ V]
    (hV : ∀ y ∈ V, A.T 2 y ∈ V)
    (hD : ∀ y ∈ V, D y ∈ V)
    (hcomm : ∀ y, A.T 2 (D y) = D (A.T 2 y))
    (hcas : ∀ y, A.casimir (D y) = D (A.casimir y))
    (hker : ∀ y z, D z = 0 → B (D y) z = 0)
    (he : ∀ {t : ℝ} {u v : E}, A.Pair β t u v → D u = 0)
    (hx : x ∈ V) (hs : A.casimir x = β • x) : D x = 0 := by
  let U := V ⊓ Module.End.eigenspace A.casimirMap β
  have hu (y : E) (hy : y ∈ U) : A.casimir y = β • y :=
    Module.End.mem_eigenspace_iff.mp hy.2
  have hT (y : E) (hy : y ∈ U) : A.T 2 y ∈ U := by
    refine ⟨hV y hy.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [Grading.Action.casimirMap_apply,h.casimir_T,hu _ hy,map_smul]
  let M := U.map D
  have hle : M ≤ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact hD z hz.1
  have hE (y : M) : A.casimir (y:E) = β • (y:E) := by
    obtain ⟨z,hz,hz'⟩ := y.property
    rw [← hz',hcas,hu _ hz,map_smul]
  have hM (y : E) (hy : y ∈ M) : A.T 2 y ∈ M := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨A.T 2 z,hT z hz,(hcomm z).symm⟩
  have hzero (z : M) (hz : D (z:E) = 0) : z = 0 := by
    obtain ⟨y,_,hy⟩ := z.property
    have hh := hker y z hz
    rw [hy] at hh
    exact Subtype.ext (hb.toPositive.zero hh)
  by_contra hne
  have hm : D x ∈ M := ⟨x,⟨hx,Module.End.mem_eigenspace_iff.mpr hs⟩,rfl⟩
  have : Nontrivial M := ⟨⟨⟨D x,hm⟩,0,fun eq => hne (congrArg Subtype.val eq)⟩⟩
  have : FiniteDimensional ℝ M := Submodule.finiteDimensional_of_le hle
  let T : Module.End ℝ M := (A.T 2).restrict hM
  obtain ⟨t,u,v,hu',hv',hn⟩ := (hb.toPositive.restrict M).skew_pair T
    (fun y z => hb.skew h _ _ _)
  have hp : A.Pair β t u v :=
    ⟨hE u,hE v,congrArg Subtype.val hu',congrArg Subtype.val hv',
      hn.imp (fun hne heq => hne (Subtype.ext heq)) (fun hne heq => hne (Subtype.ext heq))⟩
  exact hn.elim (fun hne => hne (hzero u (he hp))) (fun hne => hne (hzero v (he hp.swap)))

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
