module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Mask
import Mathlib.Tactic.Ring

/-! Masks commute with grouping when every group uses one choice.
Two consecutive groupings also agree with a single grouping of
the product width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (grouped combine width_combine child child_mem grid group)
open Carrier.Tier (mix)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A B : Type} [Fintype A] [Fintype B] {c : Site} {L M : ℕ}

def children (g : ℕ) (S : Set Site) := {i | Block.index 0 g i ∈ S}

theorem child_in (g : ℕ) (S : Set Site) (i : Site) (d : ↥(box g)) :
    child g i d ∈ children g S ↔ i ∈ S := by
  simp only [children,Set.mem_ofPred_eq,Block.mem_tile.mp (child_mem g i d)]

def castWidth (P : Sensor A c L) (h : L = M) : Sensor A c M where
  read := P.read
  measurable := P.measurable
  support := by subst M; exact P.support

theorem same_pair_group (P : Sensor A c L) (Q : Sensor B c L) (g : ℕ) :
    Same (grouped (P.pair Q) g) ((grouped P g).pair (grouped Q g)) := by
  let e : Word (A × B) g ≃ Word A g × Word B g :=
    Equiv.arrowProdEquivProdArrow _ (fun _ => A) fun _ => B
  intro i
  refine Matching.of_equiv e fun σ w => ?_
  exact Finset.prod_mul_distrib

theorem same_mask_group {g : ℕ} (P : Sensor A c L) (a : Law A) (b : Law (Word A g))
    (S : Set Site) :
    Same (grouped (masked P a (children g S)) g) (masked (grouped P g) b S) := by
  intro i
  by_cases hi : i ∈ S
  · refine Matching.of_equiv (Equiv.refl _) fun σ w => ?_
    rw [masked_in _ _ hi]
    exact Finset.prod_congr rfl fun d _ =>
      congrArg (fun l : Law A => l.mass (w d)) (masked_in P a ((child_in g S i d).mpr hi) σ)
  · have he (σ : Ω) :
        (grouped (masked P a (children g S)) g).read σ i = Law.array (fun _ : ↥(box g) => a) := by
      exact congrArg Law.array (funext fun d => masked_out P a (mt (child_in g S i d).mp hi) σ)
    simp_rw [he,masked_out _ _ hi]
    exact Matching.constant _ _

theorem same_mix_group [Nonempty A] [Nonempty B] (P : Sensor A c L) (Q : Sensor B c L)
    (g : ℕ) (S : Set Site) :
    Same (grouped (mix P Q (children g S)) g) (mix (grouped P g) (grouped Q g) S) := by
  refine same_mix _ _ (fun i hi => ?_) (fun i hi => ?_)
  · exact (Matching.array (I := ↥(box g))
      (P := fun d σ => P.read σ (child g i d))
      (Q := fun d σ => (mix P Q (children g S)).read σ (child g i d))
      fun d => matching_in P Q ((child_in g S i d).mpr hi)).symm
  · exact (Matching.array (I := ↥(box g))
      (P := fun d σ => Q.read σ (child g i d))
      (Q := fun d σ => (mix P Q (children g S)).read σ (child g i d))
      fun d => matching_out P Q (mt (child_in g S i d).mp hi)).symm

theorem child_grid (g k : ℕ) (i : Site) (b : ↥(box g)) (d : ↥(box k)) :
    child (combine g k) i (grid g k (b,d)) = child k (child g i b) d := by
  change Block.width (combine g k) • i + (Block.width k • b.val + d.val) =
    Block.width k • (Block.width g • i + b.val) + d.val
  rw [width_combine,mul_smul,smul_add,add_assoc]

theorem same_group_group (P : Sensor A c L) (g k : ℕ) {M : ℕ} (h : combine (combine g k) L = M)
    (h' : combine g (combine k L) = M) :
    Same (castWidth (grouped P (combine g k)) h)
      (castWidth (grouped (grouped P k) g) h') := by
  intro i
  refine Matching.of_equiv (group A g k) fun σ w => ?_
  have he := Fintype.prod_equiv (grid g k)
    (fun p => (P.read σ (child k (child g i p.1) p.2)).mass (w (grid g k p)))
    (fun d => (P.read σ (child (combine g k) i d)).mass (w d))
    (fun p => by rw [child_grid])
  rw [Fintype.prod_prod_type] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
