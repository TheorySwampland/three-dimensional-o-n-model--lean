module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.GradientDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Weight

/-! One common finite-region potential has the exact conditional
gradient at every site in its inner half. Its correction at the outer
edge is retained throughout the formal cancellation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (adjusted_inside adjusted_sum adjusted_moderate gradient_apply touch touch_zero contribution_zero)
open Meet.Restart.Layer renaming adjusted → ball
open Reference.LocalTest renaming Density → Tilt
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {ι : Type} [Fintype ι] [DecidableEq ι] (e : Estimates hk)

variable (hh : Homogeneous q) (h : Series ι (regular hk)) (hz : term 0 h = 0)

def energy (D : ℕ) (d : ι →₀ ℕ) := ball hk hh (term d h) D

include hz in
omit [Fintype ι] [DecidableEq ι] in
theorem energy_zero (D : ℕ) : energy hh h D 0 = 0 := by
  rw [energy,hz]
  apply Subtype.ext
  have hs := adjusted_sum hk hh 0 D
  simp only [contribution_zero] at hs
  exact hs.unique hasSum_zero

def tilt (D : ℕ) : Tilt ι e := boltzmann e (energy hh h D) (energy_zero hh h hz D)

omit [Fintype ι] in
theorem moderate (d : ι →₀ ℕ) :
    Insertion.Moderate (fun D => (tilt e hh h hz D).entry d) :=
  Insertion.moderate_entry e (energy_zero hh h hz)
    (fun k => adjusted_moderate hk hh (term k h)) d

theorem canonical {D : ℕ} {i : Site} (hi : i ∈ box (D/2)) (z : Series ι (regular hk)) :
    lift ((tilt e hh h hz D).gamma i) z = lift ((weight_root e h hz hh i).gamma i) z := by
  let H := energy hh h D
  let G := fun d => touch hk hh i (term d h)
  have hu : G 0 = 0 := by unfold G; rw [hz,touch_zero]
  have hv : (H-G) 0 = 0 := by rw [Pi.sub_apply,hu,sub_zero]; exact energy_zero hh h hz D
  have hp (d) : eliminate e i ((H-G) d) = (H-G) d := by
    have he := adjusted_inside hk hh e (term d h) hi
    rw [gradient_apply] at he
    change (H d).val - condition q i (H d).val = (G d).val - condition q i (G d).val at he
    rw [sub_eq_sub_iff_sub_eq_sub] at he
    exact Subtype.ext ((map_sub (condition q i) _ _).trans he.symm)
  let P := fun (_ : ι →₀ ℕ) (f : Unit → regular hk) => eliminate e i (f ()) = f ()
  have he : (boltzmann e (H-G) hv).excludes i := by
    intro d
    exact boltzmann_induction e (fun _ : Unit => H-G) (fun _ => hv) P
      (Subtype.ext (condition_one i)) (fun _ => map_zero _)
      (fun _ _ _ hf hg => (map_add _ _ _).trans (congrArg₂ (· + ·) hf hg))
      (fun _ _ f g hf hg => fixed_times e i (f ()) hf (g ()) hg)
      (fun _ c _ hf => (map_smul _ _ _).trans (congrArg (c • ·) hf)) hp d
  have hm : ∀ {J : (ι →₀ ℕ) → regular hk} (hJ : J 0 = 0), J = H →
      boltzmann e J hJ = tilt e hh h hz D := by
    rintro _ _ rfl
    rfl
  have hw : (tilt e hh h hz D).operator =
      (boltzmann e (H-G) hv).operator * (weight_root e h hz hh i).operator :=
    (congrArg Reference.LocalTest.Density.operator (hm _ (sub_add_cancel H G))).symm.trans
      (boltzmann_add e (H-G) G hv hu)
  exact Reference.LocalTest.Density.canonical he hw z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
