module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Trade
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Limit

/-! Upgrade pointwise rapid convergence of posterior operators to a
single spatial seminorm estimate on all inputs. The scalar combinations
are the same absolutely summable probes as in the continuity theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Reference Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment times)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control renaming Bound → RegularBound
open Insertion (moment moment_nonneg moment_zero moment_add moment_product moment_step)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
open Letter.Period.Local.Control (of_absolute combine exists_linear point point_norm combine_point)

theorem uniform (U : ℕ → Module.End ℝ (regular hk))
    (hU : ∀ n, RegularBound (fun x : regular hk => ‖(U n x).val‖))
    (hb : ∀ x, BddAbove (Set.range fun n => ‖(U n x).val‖)) :
    ∃ g : regular hk → ℝ, RegularBound g ∧ ∀ n x, ‖(U n x).val‖ ≤ g x := by
  let g := fun x => ⨆ n, ‖(U n x).val‖
  refine ⟨g,of_absolute ?_ ?_,fun n x => le_ciSup (hb x) n⟩
  · intro c x
    simp only [g,map_smul,Submodule.coe_smul_of_tower,norm_smul,Real.mul_iSup_of_nonneg
      (norm_nonneg c)]
  intro x hx
  choose V hV using fun n => exists_linear hx (hU n)
  obtain ⟨C,hC⟩ := banach_steinhaus (g := V) (fun c => by
    obtain ⟨B,hB⟩ := hb (combine hx c)
    exact ⟨B,fun n => by rw [hV]; exact hB (Set.mem_range_self n)⟩)
  refine ⟨C,fun n => ciSup_le fun j => ?_⟩
  rw [← combine_point hx n,← hV]
  exact (V j).le_of_opNorm_le (hC j) _ |>.trans
    (mul_le_of_le_one_right ((norm_nonneg _).trans (hC j)) (point_norm n))

theorem one_le (x : regular hk) : moment 1 x ≤ ‖x.val‖ := by
  rw [moment,← toReal_eLpNorm,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem remainder {U : ℕ → Module.End ℝ (regular hk)} {T : Module.End ℝ (regular hk)}
    (hU : ∀ n, RegularBound (fun x : regular hk => ‖(U n x).val‖))
    (hT : RegularBound (fun x : regular hk => ‖(T x).val‖))
    (h : ∀ x, Insertion.Close (fun n => U n x) (fun _ => T x)) (k : ℕ) :
    ∃ g : regular hk → ℝ, RegularBound g ∧
      ∀ n x, stageWeight k n * moment 1 (U n x - T x) ≤ g x := by
  let W := fun n => stageWeight k n • (U n - T)
  have hw (n) (x) : ‖(W n x).val‖ = stageWeight k n * ‖(U n x - T x).val‖ := by
    simp only [W,LinearMap.smul_apply,LinearMap.sub_apply,Submodule.coe_smul_of_tower,
      norm_smul,Real.norm_of_nonneg (weight_nonneg ..)]
  have hm (n) : RegularBound (fun x => ‖(W n x).val‖) := by
    refine (((hU n).add hT).smul (weight_nonneg k n)).mono fun x => ?_
    rw [hw,Submodule.coe_sub]
    exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (weight_nonneg ..)
  have hb (x) : BddAbove (Set.range fun n => ‖(W n x).val‖) := by
    obtain ⟨C,hC⟩ := (h x 2 le_rfl k).tendsto_atTop_zero.bddAbove_range
    refine ⟨C,?_⟩
    rintro _ ⟨n,rfl⟩
    dsimp only
    rw [hw]
    exact (mul_le_mul_of_nonneg_left (Moment.two_le le_rfl
      (regular_moment (U n x - T x) 2)) (weight_nonneg k n)).trans (hC (Set.mem_range_self n))
  obtain ⟨g,hg,hu⟩ := uniform W hm hb
  refine ⟨g,hg,fun n x => ?_⟩
  simp only [hw] at hu
  exact (mul_le_mul_of_nonneg_left (one_le _) (weight_nonneg k n)).trans (hu n x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
