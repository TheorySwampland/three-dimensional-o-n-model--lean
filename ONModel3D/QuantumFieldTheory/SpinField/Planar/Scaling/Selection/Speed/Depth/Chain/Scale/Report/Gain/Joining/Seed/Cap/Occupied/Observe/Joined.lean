module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Admitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a fixed middle graph divide by the two exterior prices only. The induced bilinear table ignores numbering in each exterior slot independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution (inventory multiplier)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Lens (View Away light)
open Belt (axis excess)
open Real (exp log)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r R U s q ζ B : ℝ}
    {v : View F c r} {M : Model F} {J g u : Graph}
    {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {C A Δ : ℝ}
    (p : Grade.Raw l b η C A Δ)

def joined (v : View F c r) (M : Model F) (U : ℝ) (J : Graph) (x : Graph × Graph) :=
  if Admitted v M U true J x.1 ∧ Admitted v M U false J x.2 then
    Belt.joined p v J (Belt.axis M J) x.1 x.2 else 0

theorem joined_measurable {X : Type} [MeasurableSpace X] (v : View F c r) (M : Model F)
    (U : ℝ) {J g u : X → Graph} (hJ : Measurable J) (hg : Measurable g) (hu : Measurable u) :
    Measurable (fun x => joined p v M U (J x) (g x,u x)) :=
  Measurable.ite ((measurable_admitted v M U true hJ hg).inter
    (measurable_admitted v M U false hJ hu)) (middle_read p v M hJ hg hu) measurable_const

theorem joined_point (hg : Admitted v M U true J g) (hu : Admitted v M U false J u) :
    joined p v M U J (g,u) = Belt.joined p v J (Belt.axis M J) g u := ite_eq_left ⟨hg,hu⟩

theorem joined_order (hf : Fit F) (v : View F c r) (M : Model F) (U : ℝ) (J g f u y : Graph)
    (he : inventory g = inventory f) (hd : inventory u = inventory y) :
    joined p v M U J (g,u) = joined p v M U J (f,y) := by
  by_cases hx : Admitted v M U true J g ∧ Admitted v M U false J u
  · rw [joined_point p hx.1 hx.2,joined_point p (hx.1.permute he) (hx.2.permute hd),
      Belt.joined,Belt.joined,state_order b p.L p.D hf hx.1.1 he,
        state_order b p.L p.D hf hx.2.1 hd]
  have hy : ¬(Admitted v M U true J f ∧ Admitted v M U false J y) :=
    fun h => hx ⟨h.1.permute he.symm,h.2.permute hd.symm⟩
  exact (ite_eq_right hx).trans (ite_eq_right hy).symm

theorem joint_price (hf : Fit F) (hB : 0 ≤ B) (hs : 0 < s) (hζ : 0 < ζ)
    (hl : ζ ≤ M.loss)
    (h : ∀ {g u}, Admitted v M U true J g → Admitted v M U false J u →
      |Belt.joined p v J (Belt.axis M J) g u| ≤ B * exp (ζ*log (2/r)) *
        ((light M ζ hζ).price 2 g * (light M ζ hζ).price 2 u)) :
    Folded.Weight M s (budget M s r B ζ) (joined p v M U J) := by
  refine ⟨joined_measurable p v M U measurable_const measurable_fst measurable_snd,?_,
    joined_order p hf v M U J⟩
  intro g u
  have ha := M.price_pos s g
  have hb := M.price_pos s u
  have hm : 0 < multiplier M s 2 := Real.exp_pos _
  by_cases hd : Admitted v M U true J g ∧ Admitted v M U false J u
  · rw [joined_point p hd.1 hd.2]
    refine (h hd.1 hd.2).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (routed M hs hζ hl g) (routed M hs hζ hl u)
        ((light M ζ hζ).price_pos _ _).le (mul_pos hm ha).le)
          (mul_nonneg hB (Real.exp_pos _).le)).trans_eq ?_)
    unfold budget
    ring
  change |if Admitted v M U true J g ∧ Admitted v M U false J u then _ else 0| ≤ _
  rw [ite_eq_right hd,abs_zero,budget]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
