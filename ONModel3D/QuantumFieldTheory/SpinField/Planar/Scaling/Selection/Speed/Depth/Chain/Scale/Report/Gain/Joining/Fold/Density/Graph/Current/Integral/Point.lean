module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Definition
import Mathlib.Tactic.Ring

/-! Restore both time discounts and the geometric payment before comparing a measured or a projected entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Tuning Hulled)
open Resolve (Both branch)
open Real (exp log)
open Time (Margin)
open Term (Address budget)
open scoped Topology Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5100
variable {κ : Type} {F : Frame κ} {δ γ : ℝ}

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : Rate F δ γ)

local notation "Inputs" => Both (X →L[ℝ] (ι → ℝ))
local notation "Outputs" => Both (X →L[ℝ] Table.Map Hulled)
local notation "W" => Table.Map (Address ι)

theorem point (D : Hulled → Prop) (a j : ℤ) (p : Hulled)
    (x : W) (z : Inputs) (y : X) (t u : ι → ℝ)
    (hx : ∀ i, x (a,j,p,i) = (budget ι F D).fee c.ε (a,j,p,i) * t i)
    (hz : ∀ i, branch (a+j) z y i = c.ρ^(a+j).natAbs * u i) :
    pulse c X ι j a x z y p =
      ∑ i, γ^a.natAbs * Term.pay F δ p * Time.discount F (δ/2)^j.natAbs * t i * u i := by
  rw [pulse_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i,hz i,← cancel c D a j p i]
  ring

open Network.Flow.Joint.Change (solution)

variable [DiscreteMeasurableSpace ι] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {α u : Wide}
    {K : Table.Map F.Tone → Address ι → ℝ}

omit [DiscreteMeasurableSpace ι] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [MeasurableSpace ι] in
theorem combine {r : ℕ} {P : (Fin r → ℝ) →L[ℝ] (ι → ℝ)}
    {L : Fin r → ℝ} {t : ι → ℝ} (h : ∀ k, ∑ i, t i * Flow.entry i k P = L k)
    (y : Fin r → ℝ) : (∑ i, t i * P y i) = ∑ k, y k * L k := by
  simp only [Flow.apply_eq_sum P y,mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem compatible {h : Margin F δ} (hc : Compatible B α u h K) :
    ∀ᶠ z in 𝓝 (F.slice o α.width), ∀ (a j : ℤ) (p : Hulled) (x : Fin r → ℝ),
      let L := solution B u (F.widen α.val u.val z)
      (∑ i, γ^a.natAbs * Term.pay F δ p * Time.discount F (δ/2)^j.natAbs *
        K z (a,j,p,i) * L x i) =
      γ^a.natAbs * phaseEntry Hulled r (Time.discount F δ) j
        (Term.layer h B α (F.put o α.width z)) x p := by
  filter_upwards [hc] with z hz a j p x
  refine Eq.trans ?_ (congrArg (γ^a.natAbs * ·)
    (((combine (hz a j p) x).trans (Term.layer_entry h B α (F.put o α.width z) j x p).symm)))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
