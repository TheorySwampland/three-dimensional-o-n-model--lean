module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Cost

/-! The pressure family uses the actual sampled disk and arc
entropies in every entry. Its cap order holds for every positive
spacing, with no exception for a preliminary stretch of meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Readout

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Critical NonGaussian
open Selection.Speed (spacing)
open Potential (cutoff cutoff_range)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {I : Set ℝ} {F : Finset Sweep.Site → ℝ} {M : ℝ} {ρ : ProbabilityMeasure ℝ}
    (H : Readout ν S p F I) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hs : StripEntropy F M) (hc : IsCompact I)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ I)

include H hρ in
theorem support : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2 :=
  hρ.mono fun _ hκ => H.sector hκ

def family : Potential.Pressure.Family ν S p where
  impulse T n := H.tracks_impulse.measurement hν hS hp hc hρ T n
    (fun s => impulse_observed F (observed_inner (H.support hρ) T s) (observed_scale ..))
  cap T n j := (H.tracks_cap hs.site j).measurement hν hS hp hc hρ T n
    (fun s => cap_observed F (observed_inner (H.support hρ) T s) (observed_scale ..) _)
  order T _ n _ _ hij := .of_forall fun a =>
    test_order hs (H.support hρ) T n (-log a.val) hij

theorem impulse_mesh (T : ℝ) (n : ℕ) (s : ℝ) :
    ((H.family hν hS hp hs hc hρ).impulse T n).mesh (spacing s) =
      test ρ T n s (impulse F) := by
  change test ρ T n (-log (exp (-s))) _ = _
  rw [log_exp,neg_neg]

theorem cap_mesh (T : ℝ) (n j : ℕ) (s : ℝ) :
    ((H.family hν hS hp hs hc hρ).cap T n j).mesh (spacing s) =
      test ρ T n s (fun R r => cap F R r j) := by
  change test ρ T n (-log (exp (-s))) (fun R r => cap F R r j) = _
  rw [log_exp,neg_neg]

theorem difference (T : ℝ) (n j : ℕ) (s : ℝ) :
    ((H.family hν hS hp hs hc hρ).impulse T n).mesh (spacing s) -
      ((H.family hν hS hp hs hc hρ).cap T n j).mesh (spacing s) =
      test ρ T n s (fun R r => Lattice.value F R r (j+5)) := by
  rw [impulse_mesh,cap_mesh,test_identity F (H.support hρ)]

theorem net_limit {t : ℕ → ℝ} {P : FieldLaw 2} (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun j => Scaling.law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 P))
    (T : ℝ) (n j : ℕ) :
    let E := (H.family hν hS hp hs hc hρ).experiment hν hS hp
    Tendsto (fun i => test ρ T n (t i) (fun R r => Lattice.value F R r (j+5)))
      atTop (𝓝 (E.impulse T n P - E.cap T n j P)) := by
  let B := H.family hν hS hp hs hc hρ
  have hv : Vanishing (spacing ∘ t) := tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hi := (B.impulse T n).limit _ _ hv hl
  have hj := (B.cap T n j).limit _ _ hv hl
  exact (hi.sub hj).congr fun i => H.difference hν hS hp hs hc hρ T n j (t i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Readout
end
