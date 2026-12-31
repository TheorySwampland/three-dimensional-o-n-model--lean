module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Relation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Path.Definition

/-! Compose the comparisons along the finite rotation chain,
using arbitrary aligned phases for the intermediate pairs. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Loop.Time
open Set Metric Filter MeasureTheory
open Loop.Ratio (radius)
open Refined.Latitude (belt widths)
open UniqueCFT.Modular.Inclusion (Ground)

variable {θ : ℝ} {p q p' q' : Aim}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {t : ℝ × ℝ → ℝ}

def Supplied (G : Ground H) (x : H) : Prop :=
  ∀ θ ∈ belt, ∀ {φ f}, Path.Step φ f → Move G x θ φ f

variable [TopologicalSpace.SeparableSpace H] (h : Bundle G x τ V) (g : Supplied G x)

include h g

theorem Bundle.chain (i : Bool) (ht : θ ∈ belt) (hc : Path.Chain p q p' q') :
    ∀ᵐ r : ℝ, r ∈ widths → Equivalent G x (θ,r) (combine i p q θ r) (combine i p' q' θ r) := by
  induction hc with
  | refl => exact .of_forall fun _ _ => .inl rfl
  | move hs hp hq hp' hq' => exact h.step i ht hp hq hp' hq' (g θ ht hs)
  | symm _ ih =>
    filter_upwards [ih] with r he hr
    exact (he hr).symm
  | trans _ _ ih ih' =>
    filter_upwards [ih,ih'] with r he he' hr
    exact (he hr).trans (he' hr)

theorem Bundle.read (hc : Dyadic.Choices G x t) (i : Bool) (ht : θ ∈ belt)
    (hm : Path.Chain p q p' q') :
    ∀ᵐ r : ℝ, r ∈ widths →
      Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (combine i p q θ r) →
      Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (combine i p' q' θ r) →
      Slice.entropy G x t (θ,r) (combine i p q θ r) =
        Slice.entropy G x t (θ,r) (combine i p' q' θ r) := by
  filter_upwards [h.chain g i ht hm] with r he hr
  exact (he hr).entropy hc ⟨ht,hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
