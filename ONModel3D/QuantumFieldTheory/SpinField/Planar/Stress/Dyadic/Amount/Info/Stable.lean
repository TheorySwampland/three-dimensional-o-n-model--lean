module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Tree

/-!
# Information retained along a probe tree

The debit can be checked on any completion of the fixed blocks.
Consequently the endpoint estimate can be averaged using each true
conditional law separately.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

section

variable {Ω : Type} [MeasurableSpace Ω] {V₀ U V : Finset Site} {o v : Site}
    {x y z w : Ω} {n : ℕ} {P : World Ω V₀} {T : Tree o}

structure Stable (P : World Ω V₀) (n : ℕ) (V : Finset Site)
    (x y : Ω) (T : Tree o) : Prop where
  depth : T.seen.card ≤ n
  fresh : ∀ v ∈ V, v ∉ T.seen
  clear : ∀ v ∈ V, v ∉ T.marks
  credit : ∀ z w, P.toBlocks.fixed V z x → P.toBlocks.fixed V w y →
    T.debit ≤ ∑ i ∈ T.seen, (P.score i z + P.score i w)

theorem stable_seed (P : World Ω V₀) (n : ℕ) (x y : Ω) (ho : o ∉ V) :
    Stable P n V x y (Tree.seed o) := by
  refine ⟨by simp [Tree.seed],fun _ _ => Finset.notMem_empty _,?_,?_⟩
  · intro v hv
    exact fun h => ho ((Finset.mem_singleton.mp h) ▸ hv)
  · intro z w _ _
    simp [Tree.seed]

theorem Blocks.extend {B : Blocks Ω} (hz : B.fixed V z x)
    (hu : U ⊆ V) {a : Ω} (ha : B.fixed U a z) : B.fixed V a x :=
  fun i hi => (B.equiv i).trans (ha i (mt (@hu i) hi)) (hz i hi)

theorem Stable.restrict (h : Stable P n V x y T)
    (hu : U ⊆ V) (hz : P.toBlocks.fixed V z x) (hw : P.toBlocks.fixed V w y) :
    Stable P n U z w T :=
  ⟨h.depth, fun i hi => h.fresh i (hu hi),fun i hi => h.clear i (hu hi),
    fun a b ha hb => h.credit a b (Blocks.extend hz hu ha) (Blocks.extend hw hu hb)⟩

theorem Stable.advance (h : Stable P n V x y T) (hl : T.seen.card < n)
    (hv : v ∈ V) (ha : T.Near v) {M : Finset Site} (hm : M ⊆ patch v)
    (hu : U ⊆ V) (ho : v ∉ U) (hd : Disjoint U M)
    (hz : P.toBlocks.fixed V z x) (hw : P.toBlocks.fixed V w y)
    {t : ℝ} (ht : ∀ a b, P.toBlocks.fixed U a z → P.toBlocks.fixed U b w →
      t ≤ P.score v a + P.score v b) :
    Stable P n U z w (T.advance ha (h.fresh v hv) M hm t) := by
  have h' := h.restrict hu hz hw
  constructor
  · simp only [Tree.advance,Finset.card_insert_of_notMem (h.fresh v hv)]
    exact hl
  · intro u hU he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact ho hU
    · exact h'.fresh u hU he
  · intro u hU he
    rcases Finset.mem_union.mp he with he|he
    · exact h'.clear u hU he
    · exact Finset.disjoint_left.mp hd hU he
  · intro a b h₁ h₂
    simp only [Tree.advance,Finset.sum_insert (h.fresh v hv)]
    rw [add_comm T.debit]
    exact add_le_add (ht a b h₁ h₂) (h'.credit a b h₁ h₂)

theorem Stable.stop (h : Stable P n V x y T) (hd : T.seen.card = n)
    {W : Ω → ℝ} (hW : ∀ a, Real.exp (2 * ∑ i ∈ T.seen, P.score i a) ≤ W a)
    (hz : P.toBlocks.fixed V z x) (hw : P.toBlocks.fixed V w y) :
    Real.exp (decay * n) ≤ T.weight + W z + W w := by
  have hp (a) := (Real.exp_pos _).le.trans (hW a)
  by_cases he : T.debit ≤ decay * n
  · have h₀ : Real.exp (decay * n) ≤ T.weight := by
      rw [Tree.weight,hd]
      exact growth (hd ▸ T.count) he
    linarith [hp z,hp w]
  have hl := h.credit z w hz hw
  rw [Finset.sum_add_distrib] at hl
  by_cases ha : decay * n ≤ 2 * ∑ i ∈ T.seen, P.score i z
  · linarith [(Real.exp_le_exp.mpr ha).trans (hW z),hp w,T.weight_pos]
  have hb : decay * n ≤ 2 * ∑ i ∈ T.seen, P.score i w := by linarith
  linarith [(Real.exp_le_exp.mpr hb).trans (hW w),hp z,T.weight_pos]

end

abbrev Forest (O : Finset Site) := ∀ o : ↥O, Tree o.val

variable {O : Finset Site} {v : Site}

namespace Forest

def seed (O : Finset Site) : Forest O := fun o => Tree.seed o

variable (F : Forest O)

def weight : ℝ := ∑ o, (F o).weight

def rest (o : ↥O) : ℝ := ∑ j ∈ Finset.univ.erase o, (F j).weight

def clear (v : Site) : Prop := ∀ o, ∀ j ∈ (F o).marks, 3 < ‖v-j‖

def candidate (V : Finset Site) (o : ↥O) (v : Site) : Prop :=
  v ∈ V ∧ F.clear v ∧ (F o).Near v

theorem split (o : ↥O) : F.weight = F.rest o + (F o).weight := by
  rw [weight,rest,add_comm,Finset.add_sum_erase _ (fun j => (F j).weight) (Finset.mem_univ o)]

theorem rest_nonneg (o : ↥O) : 0 ≤ F.rest o :=
  Finset.sum_nonneg fun i _ => (F i).weight_pos.le

theorem weight_nonneg : 0 ≤ F.weight := Finset.sum_nonneg fun i _ => (F i).weight_pos.le

theorem weight_update (o : ↥O) (T : Tree o.val) :
    Forest.weight (Function.update F o T) = F.rest o + T.weight := by
  let G : Forest O := Function.update F o T
  have hr : G.rest o = F.rest o := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show G i = F i from Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
  rw [G.split o,hr,show G o = T from Function.update_self ..]

end Forest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
