module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Gauge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Terminal
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment

/-! Positive-density marked roots cannot sustain a common lower bound
on the reflected square at every fixed return distance. All histories,
deficits and pair bounds are tested only at the marked roots. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Collision Filter NonGaussian QFTInfra.Foundation QFTInfra.WightmanAxiom
open Collision.Fusion (Slope)
open FirstZero.Return (Tail)
open Return (Schedule middle Family)
open scoped Topology

variable {D α B ε C : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2} {E : Set ℕ} {ρ : Slope}

theorem impossible_of_square (hF : Family s F) (hE : E ⊆ middle)
    (hden : IntegerCharge.Growth.Return.Dense E) (hα : 0 < α) (hB : 0 < B)
    (hh : History s E α B) (hε : 0 < ε) (hsq : Square s E ε)
    (hneg : ∀ U : Tail, E ∈ U.val → fourthCumulant (F U) first (fun _ => plateau) < 0) :
    False := by
  obtain ⟨c,hc,hd⟩ := hh.axis hα hB
  obtain ⟨q,he,hr⟩ := IntegerCharge.Growth.Return.selection hden
    (Return.Recurrence.test F) (measurable_test hF)
  have hs := shape hF hα hB hh hc hd he.centre
  have hsmall := singular hF hα hB hh hc hd he.centre
  have ht := distant hF hα hB hh hc hd he.centre
  have hp := price hF hE hα hB hh hc hd he
  have hS := isLatticeField (N := 2) (fun _ => ⟨1,zero_lt_one⟩)
  exact hsq.contradiction hε hF he (hneg _ he.centre) hs hp ht
    (realize hF hα hB hh he.centre hs hsmall hS) (fun {_ _ _} ht => return_windows hF hE hc hd he hr ht)

theorem impossible (hF : Family s F) (hE : E ⊆ middle)
    (hden : IntegerCharge.Growth.Return.Dense E) (hα : 0 < α) (hB : 0 < B)
    (hh : History s E α B) (hC : 1 ≤ C) (hp : Pairs s E ρ C)
    (hneg : ∀ U : Tail, E ∈ U.val → fourthCumulant (F U) first (fun _ => plateau) < 0) :
    False := by
  obtain ⟨c,hc,hd⟩ := hh.axis hα hB
  obtain ⟨ε,hε,hsq⟩ := hp.square hc hd hC
  exact impossible_of_square hF hE hden hα hB hh hε hsq hneg

/-- A uniform gap on the marked rows already gives strict negativity
for every marked limiting law. -/
theorem negative (hF : Family s F) (hε : 0 < ε)
    (hg : ∀ᶠ k in atTop, k ∈ E → ε ≤ -fourthCumulant (s.field k) first (fun _ => plateau))
    (U : Tail) (hu : E ∈ U.val) : fourthCumulant (F U) first (fun _ => plateau) < 0 := by
  have he : ∀ᶠ k in (U.val : Filter ℕ), k ∈ E := hu
  refine neg_pos.mp (hε.trans_le (ge_of_tendsto
    (NonGaussian.Ratio.tendsto_fourthCumulant (hF.limit U) first (fun _ => plateau)).neg ?_))
  filter_upwards [he,hg.filter_mono U.property] with k hk hh
  exact hh hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
