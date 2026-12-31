module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Finite
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Finite

/-! Transfer the variable first moment estimate from finite
conditional probabilities to the true posterior, using the rapid
increment bound for the same potential. -/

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
open Letter.Period.Local.Control (posterior finite)
open Reference.Action (Series)
open Letter.Center.Test (norm_le)

def Admissible (T : Module.End ℝ (regular hk)) : Prop :=
  Trade (fun _ x => moment 1 (T x)) ∧
    ∀ k p, 2 ≤ p → RegularBound (fun x => Moment.size hk k p (T x).val)

theorem Trade.limit {U : ℕ → Module.End ℝ (regular hk)} {T : Module.End ℝ (regular hk)}
    (hU : ∀ n, RegularBound (fun x : regular hk => ‖(U n x).val‖))
    (hT : RegularBound (fun x : regular hk => ‖(T x).val‖))
    (h : ∀ x, Insertion.Close (fun n => U n x) (fun _ => T x))
    (h₁ : Trade (fun n x => moment 1 (U n x))) :
    Trade (fun _ x => moment 1 (T x)) := by
  obtain ⟨d,hd⟩ := h₁
  refine ⟨d,fun k => ?_⟩
  obtain ⟨C,hC,g,hg,hg'⟩ := hd k
  obtain ⟨u,hu,hu'⟩ := remainder hU hT h k
  refine ⟨C,hC,_,hg.add hu,fun n x => ?_⟩
  have he : moment 1 (T x) ≤ moment 1 (U n x) + moment 1 (U n x - T x) := by
    simpa only [sub_sub_cancel] using Letter.Period.Local.Control.moment_sub
      le_rfl (U n x) (U n x - T x)
  refine (mul_le_mul_of_nonneg_left he (weight_nonneg k n)).trans ?_
  rw [mul_add,← add_assoc]
  exact add_le_add (hg' n x) (hu' n x)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : Estimates hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    {x : Series ι (regular hk)} {hx : Series.term 0 x = 0}

theorem admissible (hh : Homogeneous q) (hs : Insertion.Screen e)
    (h : LocalTest.Predicts (LocalTest.weight_box e x hx) cubes.box T) (d : ι →₀ ℕ) :
    Admissible (T d) := by
  let W := LocalTest.weight_box e x hx
  let U := fun n => MvPowerSeries.coeff d ((W n).posterior (cubes.box n))
  have hu : ∀ n, RegularBound (fun y : regular hk => ‖(U n y).val‖) :=
    fun n => finite _ _ _
  have ht := posterior h.approaches d
  refine ⟨Trade.limit hu ((ht 0 2 le_rfl).mono fun y => norm_le _) ?_
    (Tested.posterior (W := W) cubes.box (Growth.boltzmann hh e x hx) d).first,ht⟩
  obtain ⟨V,hV,hc⟩ := hs.approaches hh (h := fun c => Series.term c x) hx
  intro y
  have he : V d y = T d y :=
    Subtype.ext (tendsto_nhds_unique (hV d y) (h.approaches d y))
  rw [← he]
  exact hc d y

theorem Admissible.bound {T : Module.End ℝ (regular hk)} (h : Admissible T)
    {g : regular hk → ℝ} (hg : RegularBound g) : RegularBound (fun x => g (T x)) := by
  obtain ⟨k,p,hp,C,hC,hg⟩ := hg
  exact ((h.2 k p hp).smul hC).mono fun x => hg (T x)

theorem Admissible.comp {T : Module.End ℝ (regular hk)} (h : Admissible T)
    {f : regular hk → ℝ} (hf : Trade (fun _ => f)) :
    Trade (fun _ x => f (T x)) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := h.1
  refine ⟨d+e,fun k => ?_⟩
  obtain ⟨C,hC,g,hg,hu⟩ := hd k
  obtain ⟨D,hD,u,hb,hv⟩ := he (k+d)
  refine ⟨C*D,mul_nonneg hC hD,_,(hb.smul hC).add (h.bound hg),fun n x => ?_⟩
  refine (hu n (T x)).trans ?_
  rw [← Nat.add_assoc,← add_assoc,mul_assoc C D,← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv n x) hC) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
