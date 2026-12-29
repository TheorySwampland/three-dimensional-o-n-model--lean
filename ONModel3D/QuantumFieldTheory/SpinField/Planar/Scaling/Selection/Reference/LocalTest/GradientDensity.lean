module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.RootSubstitution

/-! Only the conditional gradient of the output interaction affects the normalized single-letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Layer (gradient gradient_apply touch)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {B : Channel (width m) A}
    {hB : B.push q = q} (e : Estimates hB) (hh : Homogeneous q)
    {h g : Series ι (regular hB)}

theorem same_gradient (h0 : Series.term 0 h = 0) (g0 : Series.term 0 g = 0)
    (i : Site) (he : ∀ d, gradient hh e i (Series.term d h) = gradient hh e i (Series.term d g))
    (z : Series ι (regular hB)) :
    lift ((weight_root e h h0 hh i).gamma i) z = lift ((weight_root e g g0 hh i).gamma i) z := by
  let H := fun d => touch hB hh i (Series.term d h)
  let G := fun d => touch hB hh i (Series.term d g)
  have hz : H 0 = 0 := by unfold H; rw [h0,Meet.Restart.Layer.touch_zero]
  have hu : G 0 = 0 := by unfold G; rw [g0,Meet.Restart.Layer.touch_zero]
  have hv : (H-G) 0 = 0 := by rw [Pi.sub_apply,hz,hu,sub_self]
  have hk' (d) : eliminate e i ((H-G) d) = (H-G) d := by
    have ht := congrArg Subtype.val (he d)
    rw [gradient_apply,gradient_apply,sub_eq_sub_iff_sub_eq_sub] at ht
    exact Subtype.ext ((map_sub (condition q i) _ _).trans ht.symm)
  let u := boltzmann e (H-G) hv
  have he' : u.excludes i := by
    let P := fun (_ : ι →₀ ℕ) (f : Unit → regular hB) => eliminate e i (f ()) = f ()
    intro d
    exact boltzmann_induction e (fun _ : Unit => H-G) (fun _ => hv) P
      (Subtype.ext (condition_one i)) (fun _ => map_zero _)
      (fun _ _ _ hf hg => (map_add _ _ _).trans (congrArg₂ (· + ·) hf hg))
      (fun _ _ f g hf hg => fixed_times e i (f ()) hf (g ()) hg)
      (fun _ c _ hf => (map_smul _ _ _).trans (congrArg (c • ·) hf)) hk' d
  have heq := boltzmann_add e (H-G) G hv hu
  have hm : ∀ {J : (ι →₀ ℕ) → regular hB} (hJ : J 0 = 0), J = H →
      boltzmann e J hJ = boltzmann e H hz := by
    rintro _ _ rfl
    rfl
  have hw : (boltzmann e H hz).operator = u.operator * (boltzmann e G hu).operator :=
    (congrArg Density.operator (hm _ (sub_add_cancel H G))).symm.trans heq
  exact Density.canonical he' hw z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
