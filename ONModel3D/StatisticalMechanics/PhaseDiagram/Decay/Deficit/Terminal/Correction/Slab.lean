module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Slot

/-! The core is contained in an interval of the smallness hypothesis. This
works with the original mirror or with the initial lower limit zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction

open Finset Table.Partition MeasureTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
    {R r : ℕ} {A s w : ℝ} {p p₀ t : ℤ} {D : Finset Site}
    {J : Type} [DecidableEq J] [Fintype J]
    {H : (SpinConfiguration N → ℝ) → ℝ} {Q : Site → SpinConfiguration N → ℝ}

/-- The ordinary parts lie in the window starting just before the face. -/
theorem core_band (hh : Region s w A R r p) {x : Site}
    (hx : x ∈ core (slab s w R) A R r p) :
    x 0 ∈ levels (max 0 (p-1)) (10*(r:ℝ)^(2-A)) R := by
  have hx₀ := (mem_slab.mp (core_sub hx)).2.1
  have hx₁ := (hh.front (core_forward hx)).1
  have h₁ := (mem_filter.mp hx).2
  have hp : (p:ℝ)-1 ≤ (max 0 (p-1):ℤ) := by exact_mod_cast (le_max_right 0 (p-1))
  apply level_mem (by omega)
  rw [show 10*(r:ℝ)^(2-A)*R = 10 * length A R r by unfold length; ring]
  linarith [hh.length_one]

/-- The low-order operator on any nontrivial split is small. -/
def CoreSmall {Ω V : Type} [Fintype V] (r : ℕ) (H : (Ω → ℝ) → ℝ)
    (Q : V → Ω → ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], 2 ≤ Fintype.card J →
    Fintype.card J ≤ 3 → ∀ (d : J → Prop) [DecidablePred d],
      (∃ a, d a) → (∃ a, ¬d a) →
      Cross 4 (bend d (Tensor.joint H Q)) ((r:ℝ)^(-200:ℝ))

theorem slab_small (h : LowSmall (S := D) H (fun x => Q x.val) p₀ R r A)
    (ht : p₀ ≤ t+1)
    (h₂ : 2 ≤ Fintype.card J) (h₃ : Fintype.card J ≤ 3)
    (d : J → Prop) [DecidablePred d] (ha : ∃ a, d a) (hb : ∃ a, ¬d a) :
    let W := D.filter fun x => x 0 ∈ levels t (10*(r:ℝ)^(2-A)) R
    Cross 4 (bend d (clip D (fun _ => W) (Tensor.joint H Q))) ((r:ℝ)^(-200:ℝ)) := by
  intro W
  classical
  let k := Fintype.card J
  let U : (Fin k → ↥D) → ℝ := fun x =>
    if ∀ i, x i ∈ band D t (10*(r:ℝ)^(2-A)) R then Tensor.joint H (fun y : ↥D => Q y.val) x
    else 0
  have hU (a : Fin k) : Cross 4 (Tensor.slot a U) ((r:ℝ)^(-200:ℝ)) := by
    rw [cross_iff]
    exact h k (by unfold k; omega) t ht a
  let e := Fintype.equivFin J
  have he (x : J → ↥D) : clip D (fun _ => W) (Tensor.joint H Q) x = U (x ∘ e.symm) := by
    have : Nonempty (Fin k) := ⟨⟨0,by unfold k; omega⟩⟩
    let L := fun y : ↥D => Q y.val
    have hv (a) : (x a).val ∈ W ↔ x a ∈ band D t (10*(r:ℝ)^(2-A)) R := by
      simp only [W,mem_filter,(x a).property,true_and,level_iff,band,Set.mem_ofPred_eq]
    have hm : (∀ a, (x a).val ∈ W) ↔ ∀ a, x (e.symm a) ∈ band D t (10*(r:ℝ)^(2-A)) R :=
      (forall_congr' hv).trans e.symm.forall_congr_right.symm
    unfold U
    rw [clip]
    simp only [Function.comp_apply,hm]
    split_ifs
    · exact (joint_equiv H L e.symm x).symm
    · rfl
  intro _
  refine partition_cross (isCross (by norm_num : (2:ℝ) ≤ 4))
    (fun h => Cross.transpose (by norm_num) h) ?_ h₃ d ha hb
  intro a _
  exact slot_relabel (isCross (by norm_num : (2:ℝ) ≤ 4)) e a he (hU _)

theorem core_small (hh : Region s w A R r p) (hp : p₀ ≤ max 0 p)
    (h : LowSmall (S := slab s w R) H (fun x => Q x.val) p₀ R r A) :
    CoreSmall r H (fun x : ↥(core (slab s w R) A R r p) => Q x.val) := by
  intro J _ _ h₂ h₃ d _ ha hb _
  let t := max 0 (p-1)
  have ht : p₀ ≤ t+1 := by unfold t; omega
  let D := slab s w R
  let W := D.filter fun x => x 0 ∈ levels t (10*(r:ℝ)^(2-A)) R
  have h₁ : Cross 4 (bend d (clip D (fun _ => W) (Tensor.joint H Q))) ((r:ℝ)^(-200:ℝ)) :=
    slab_small h ht h₂ h₃ d ha hb
  have hc : core D A R r p ⊆ W :=
    fun x hx => mem_filter.mpr ⟨core_sub hx,core_band hh hx⟩
  exact Cross.inside (by norm_num) h₁ core_sub (fun _ => hc)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction
end
