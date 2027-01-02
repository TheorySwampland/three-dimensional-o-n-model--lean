module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Order

/-! Erase inadmissible input pairs in the measurable raw readout. The retained values descend to each graph inventory independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution (inventory)
open QFTInfra.Foundation (Point)
open Lens (View Away linked)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r R U : ℝ}
    {v : View F c r} {M : Spherical.Projection.Registration.Model F}
    {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {C A Δ : ℝ}
    (p : Grade.Raw l b η C A Δ)

def outside (v : View F c r) (M : Spherical.Projection.Registration.Model F)
    (U : ℝ) (x : Graph × Graph) :=
  if Away v M U 2 x.1 ∧ Away v M U 2 x.2 then linked p v x.1 x.2 else 0

theorem outside_measurable (v : View F c r) (M : Spherical.Projection.Registration.Model F)
    (U : ℝ) : Measurable (outside p v M U) :=
  Measurable.ite (((domain v M U).preimage measurable_fst).inter
    ((domain v M U).preimage measurable_snd)) (physical p v) measurable_const

theorem take {g h : Graph} (hg : Away v M U R g) (hh : Away v M U R h) :
    outside p v M U (g,h) = linked p v g h := ite_eq_left ⟨spread hg,spread hh⟩

theorem outside_order (hf : Fit F) (v : View F c r)
    (M : Spherical.Projection.Registration.Model F) (U : ℝ) (g f h k : Graph)
    (he : inventory g = inventory f) (hd : inventory h = inventory k) :
    outside p v M U (g,h) = outside p v M U (f,k) := by
  by_cases hx : Away v M U 2 g ∧ Away v M U 2 h
  · rw [take p hx.1 hx.2,take p (admitted hx.1 he) (admitted hx.2 hd),linked,linked,
      state_order b p.L p.D hf hx.1 he,state_order b p.L p.D hf hx.2 hd]
  have hy : ¬(Away v M U 2 f ∧ Away v M U 2 k) :=
    fun h => hx ⟨admitted h.1 he.symm,admitted h.2 hd.symm⟩
  exact (ite_eq_right hx).trans (ite_eq_right hy).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
