module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Finite

/-! The perturbation is linear in each input coefficient, with a
finite cylinder representative at the radius of the fine box plus
the maximal layer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

open StatisticalMechanics LocalTest
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)

theorem atom_add (r : ℕ) (u : Site) (f g : Hilbert q) :
    atom hk r u (f+g) = atom hk r u f + atom hk r u g := by
  simp only [atom,Tests.expand,table,word,map_add,add_smul,sum_add_distrib]

theorem atom_smul (r : ℕ) (u : Site) (a : ℝ) (f : Hilbert q) :
    atom hk r u (a • f) = a • atom hk r u f := by
  simp only [atom,Tests.expand,table,word,map_smul,smul_eq_mul,mul_smul,smul_sum]

theorem contribution_add (V : Finset Site) (r : ℕ) (h g : regular hk) :
    contribution hk V r (h+g) = contribution hk V r h + contribution hk V r g := by
  simp only [contribution,Submodule.coe_add,atom_add,sum_add_distrib]

theorem contribution_smul (V : Finset Site) (r : ℕ) (a : ℝ) (h : regular hk) :
    contribution hk V r (a • h) = a • contribution hk V r h := by
  simp only [contribution,Submodule.coe_smul_of_tower,atom_smul,smul_sum]

def potentialMap (n : ℕ) : Module.End ℝ (regular hk) where
  toFun := potential hk n
  map_add' f g := by
    apply Subtype.ext
    simp only [potential,contribution_add,sum_add_distrib,Submodule.coe_add]
  map_smul' a f := by
    apply Subtype.ext
    simp only [potential,contribution_smul,smul_sum,RingHom.id_apply,
      Submodule.coe_smul_of_tower]

def splitMap (n : ℕ) (i : Site) : Module.End ℝ (regular hk) where
  toFun := split hk n i
  map_add' f g := by
    apply Subtype.ext
    simp only [split,contribution_add,sum_add_distrib,Submodule.coe_add]
  map_smul' a f := by
    apply Subtype.ext
    simp only [split,contribution_smul,smul_sum,RingHom.id_apply,
      Submodule.coe_smul_of_tower]

theorem contribution_local {R n r : ℕ} {V : Finset Site}
    (hv : V ⊆ box R) (hr : r ≤ n) (h : regular hk) :
    (source hk).localize (box (R+n)) (contribution hk V r h) = contribution hk V r h := by
  unfold contribution
  rw [map_sum]
  refine sum_congr rfl fun u hu => atom_local hk r u h.val (N := R+n) ?_
  intro x hx
  have hu' := Critical.mem_box_norm.mp (hv hu)
  rw [mem_move_box] at hx
  rw [Critical.mem_box_norm,Nat.cast_add,add_comm]
  have he := norm_add_le (x-u) u
  rw [sub_add_cancel] at he
  exact he.trans (add_le_add (hx.trans (Nat.cast_le.mpr hr)) hu')

theorem potential_local (n : ℕ) (h : regular hk) :
    (source hk).localize (box (combine n m + n)) (potential hk n h).val =
      (potential hk n h).val := by
  simp only [potential,map_sum]
  exact sum_congr rfl fun _ hr =>
    contribution_local hk le_rfl (Nat.le_of_lt_succ (mem_range.mp hr)) h

theorem split_local (n : ℕ) (i : Site) (h : regular hk) :
    (source hk).localize (box (combine n m + n)) (split hk n i h).val =
      (split hk n i h).val := by
  simp only [split,map_sum]
  exact sum_congr rfl fun _ hr =>
    contribution_local hk inter_subset_left (Nat.le_of_lt_succ (mem_range.mp hr)) h

theorem contribution_ae (V : Finset Site) (r : ℕ) (h : regular hk) :
    ⇑(contribution hk V r h) =ᵐ[q.toMeasure]
      fun x => ∑ u ∈ V, word hk r h.val ((cubes.box r).restrict (Reference.shift u x)) := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun u => atom_ae hk r u h.val)] with x hx
  exact sum_congr rfl fun u _ => hx u

theorem potential_ae (n : ℕ) (h : regular hk) :
    ⇑(potential hk n h).val =ᵐ[q.toMeasure]
      fun x => ∑ r ∈ range (n+1), ∑ u ∈ box (combine n m),
        word hk r h.val ((cubes.box r).restrict (Reference.shift u x)) := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun r => contribution_ae hk (box (combine n m)) r h)]
    with x hx
  exact sum_congr rfl fun r _ => hx r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
