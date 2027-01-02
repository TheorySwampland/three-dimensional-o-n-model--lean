module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Generic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Bump
import Mathlib.Tactic.Linarith

/-! Choose a fixed partition and leave an empty slab of positive thickness between its two halves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open QFTInfra.Foundation Filter
open Stress.Fixed.Construction (isOpen_injective_config)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (configurationSuffixShift DistinctAxisProjections
  exists_strict_rank_cut)
open scoped Topology Classical

variable {n : ℕ} {i : Fin 3} {e : Equiv.Perm (Fin n)} {k : Fin n} {x : Config 2 n}

structure Cut (i : Fin 3) (e : Equiv.Perm (Fin n)) (k : Fin n) where
  left : ℕ
  right : ℕ
  index : Fin (left+right) ≃ Fin n
  below : ∀ j, ¬k ≤ e (index (Fin.castAdd right j))
  above : ∀ j, k ≤ e (index (Fin.natAdd left j))
  b : ℝ
  δ : ℝ
  pos : 0 < δ

namespace Cut

variable (p : Cut i e k)

def lo (j : Fin p.left) := p.index (Fin.castAdd p.right j)
def hi (j : Fin p.right) := p.index (Fin.natAdd p.left j)

theorem lo_inj : Function.Injective p.lo :=
  fun _ _ h => Fin.castAdd_injective _ _ (p.index.injective h)

theorem hi_inj : Function.Injective p.hi :=
  fun _ _ h => Fin.natAdd_injective _ _ (p.index.injective h)

def Good (x : Config 2 n) : Prop :=
  Function.Injective x ∧ (∀ j, x (p.lo j) i < p.b) ∧ ∀ j, p.b + p.δ < x (p.hi j) i

theorem nearby (hx : p.Good x) : ∀ᶠ y in 𝓝 x, p.Good y := by
  have hc (j : Fin n) : Continuous (fun y : Config 2 n => y j i) :=
    (continuous_apply i).comp (continuous_apply j)
  refine Eventually.and ((isOpen_injective_config n).mem_nhds hx.1)
    (Eventually.and (eventually_all.mpr fun j => ?_) (eventually_all.mpr fun j => ?_))
  · exact ((hc _).tendsto x).eventually (gt_mem_nhds (hx.2.1 j))
  · exact ((hc _).tendsto x).eventually (lt_mem_nhds (hx.2.2 j))

theorem exists_good (hx : Function.Injective x) (ho : StrictMono (fun j => x (e.symm j) i))
    (k : Fin n) : ∃ p : Cut i e k, p.Good x := by
  obtain ⟨b,hL,hR⟩ := exists_strict_rank_cut (fun j => x j i) e ho k
  have hb : b < x (e.symm k) i := hR _ (by simp)
  let δ := (x (e.symm k) i - b)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hb)
  let f (j : Fin n) := ¬k ≤ e j
  let L := (Fintype.equivFin {j // f j}).symm
  let R := (Fintype.equivFin {j // ¬f j}).symm
  let a := finSumFinEquiv.symm.trans ((Equiv.sumCongr L R).trans (Equiv.sumCompl f))
  have ha (j) : ¬k ≤ e (a (Fin.castAdd _ j)) := by
    simp only [a,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact (L j).property
  have hz (j) : k ≤ e (a (Fin.natAdd _ j)) := by
    simp only [a,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
    exact not_not.mp (R j).property
  let q : Cut i e k := ⟨_,_,a,ha,hz,b,δ,hd⟩
  refine ⟨q,hx,fun j => hL _ (q.below j),fun j => ?_⟩
  have hm : x (e.symm k) i ≤ x (q.hi j) i := by
    simpa only [Equiv.symm_apply_apply] using ho.monotone (show k ≤ e (q.hi j) from q.above j)
  exact lt_of_lt_of_le (show b + δ < x (e.symm k) i by unfold δ; linarith) hm

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
