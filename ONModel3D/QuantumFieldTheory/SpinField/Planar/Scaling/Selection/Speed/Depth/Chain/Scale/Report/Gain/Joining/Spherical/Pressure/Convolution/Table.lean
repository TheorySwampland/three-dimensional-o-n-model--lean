module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Collect

/-! Pull back bounded measurable tables along the genuine measure maps.
Testing on atoms is valid here because these pullbacks are available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Function
open Letter.Period.Magnetic.Initial (tuple_tested)

def Pulls {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (f : N X → N Y) : Prop :=
  ∀ T : Table.Map Y, Tested fun x => N.eval _ (f x) T

theorem Pulls.comp {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : N Y → N Z} {g : N X → N Y} (hf : Pulls f) (hg : Pulls g) :
    Pulls (fun x => f (g x)) := by
  intro T
  obtain ⟨S,hS⟩ := hf T
  obtain ⟨K,hK⟩ := hg S
  exact ⟨K,fun x => (hS _).trans (hK x)⟩

theorem test_raw (M : Model F) (s : ℝ) {f g : N Graph → ℝ} (hf : Tested f) (hg : Tested g)
    (h : ∀ x, f (M.raw s x) = g (M.raw s x)) : f = g := by
  refine hf.ext hg fun x => ?_
  obtain ⟨S,hS⟩ := hf
  obtain ⟨T,hT⟩ := hg
  have he := h x
  simp only [hS,hT,Model.raw,map_smul,_root_.smul_apply,smul_eq_mul] at he
  rw [hS,hT]
  exact mul_left_cancel₀ (M.price_pos s x).ne' he

theorem identity : Pulls (fun x : N Graph => x) := fun T => ⟨T,fun _ => rfl⟩

variable {J : Type} [Fintype J] [DecidableEq J]

theorem tensor_pull (x : J → N Graph) (i : J) :
    Pulls (fun z => tensor J (update x i z)) := by
  intro T
  let e := Fintype.equivFin J
  change Tested (fun z => N.eval _ (N.tuple (update x i z ∘ e.symm))
    (N.pre reorder measurable_reorder T))
  simp_rw [update_comp_equiv x e.symm]
  exact tuple_tested _ _ _

theorem collect_pull [Nonempty J] (M : Model F) (s : ℝ) (x : J → N Graph) (i : J) :
    Pulls (fun z => M.collect s J (update x i z)) := by
  have hu : Pulls (M.assemble s J) := by
    intro T
    exact ⟨N.pull pool (M.quotient s) measurable_pool (M.measurable_quotient s)
      zero_le_one (M.quotient_bound s) T,fun _ => rfl⟩
  exact hu.comp (tensor_pull x i)

theorem Pulls.add {f : N Graph → N Graph} (h : Pulls f) (x y : N Graph) :
    f (x+y) = f x + f y := by
  apply N.ext
  intro T
  obtain ⟨P,hP⟩ := h T
  change ∀ z, N.eval _ (f z) T = N.eval _ z P at hP
  rw [map_add,_root_.add_apply,hP,hP,hP,map_add,_root_.add_apply]

theorem Pulls.smul {f : N Graph → N Graph} (h : Pulls f) (c : ℝ) (x : N Graph) :
    f (c • x) = c • f x := by
  apply N.ext
  intro T
  obtain ⟨P,hP⟩ := h T
  change ∀ z, N.eval _ (f z) T = N.eval _ z P at hP
  rw [map_smul,_root_.smul_apply,hP,hP,map_smul,_root_.smul_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
