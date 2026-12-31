module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Table

/-! Read a compact exterior word by integrating the corresponding
spectator variables in the ordinary magnetic kernel. No pointwise
bound near spectator coincidences is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Metric Critical
open Slot (Local)
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Kernel)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net
open Stress.Shear.Net.Law (memLp_product)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q d : ℝ} {μ : FieldLaw 2}
    {L : Table.Map (Local F u)} {g : Layout F u q} {η : Wide}
    {K : Kernel 2} {b : Block}

def smearing (K : Kernel 2) (b : Block) : Kernel 2 :=
  fun k c x => ∫ y, K (k+b.n) (Fin.append c b.l) (Fin.append x y) * Window.mass b.f y

theorem smear_pair (q : ℝ) (hm : FirstZero.RegularLaw μ) (hp : RepresentsCompactMoments μ K)
    (hb : b.compact) : CompactPair q μ b.value (smearing K b) := by
  intro k c f hf
  have hc (i : Fin k) : HasCompactSupport ⇑(f (c i)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hf _)
  obtain ⟨hi,he⟩ := Stress.Shear.Net.Window.moment hm.products hp c
    (f := fun i => f (c i)) hc b.l (g := b.f) hb
  erw [integral_prod _ hi,Stress.Shear.Net.Law.color,Stress.Shear.Net.Law.color,Stress.Shear.Net.Law.inner_product,mixedMoment] at he
  unfold smearing
  refine Eq.trans ?_ (he.trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Window.density,Window.mass]
    ring
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  rfl

theorem Reads.block (h : Reads g η d L (smearing K b)) (hm : FirstZero.RegularLaw μ)
    (hp : RepresentsCompactMoments μ K) (hb : b.compact) :
    Exterior g η d μ L b.value :=
  h.exterior hm (memLp_product hm.products b.tests) (smear_pair _ hm hp hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
