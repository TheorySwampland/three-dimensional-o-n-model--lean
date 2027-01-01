module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Capacity

/-! Choose the tolerance, seed, and positive comparison radius jointly.
None depend on the terminal index or the varying correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {D : ι → ℕ → Site → Word A m → Law A}

open History (Stage)
open Joining.Projection (costAt)
open Joining.Shield.Layer (Target)
variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Balance.Track A r J b G}
    {L₀ : ℕ} {d E : ℝ} {hν : IsFreeBoundaryState betaChi ν}
    {y : ∀ j, Profile ν r κ η (u j).depth}

open Spectrum (Base)
open History (Disclosure)
open Meet.Terminal (rule)
variable {a : Rates} {Q : Letters A} {K : Channel (width m) A}
    {x : Base β K Q} {z : Calibration.Series β x.interior N a.H}

variable {M N₀ start L' L : ℕ} {C R F W B γ : ℝ}

namespace Rates

def restrict (R : ℝ) (L : ℕ) (C : ℝ) := min R (2*L*C+1)⁻¹

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem choose (hc : Meet.Mixing.Interior K)
    (hν : IsFreeBoundaryState betaChi ν) (hs : Steady ν m L) (hL : 1 ≤ L)
    (hκ : 0 < κ) (hu : κ ≤ 1) (W : ℝ) (ha : 8 ≤ start) (j : ℕ)
    (hB : 0 ≤ B) (hγ : 0 < γ) (hM : 1025 ≤ M) (hN : 4 ≤ N₀) (hd : 0 < d)
    (hE : 0 < E) (fee : ℝ) (L' : ℕ) (hR : 0 < R) (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∃ (a : Rates) (δ : ℝ), Profile.Uniform ν m L κ W start j B γ a.seed ∧
      Capacity hc fee δ a.H ∧ a.M = M ∧ a.depth = N₀ ∧ a.d = d ∧ a.E = E ∧
      a.L = L' ∧ a.η ≤ R ∧ a.C = C ∧ a.F = F+1 := by
  obtain ⟨c,_,_,h₀⟩ := Profile.uniform hν hs hL hκ hu W ha j hB hγ
  obtain ⟨δ,H,h₁⟩ := Experiment.capacity hc fee
  have hp : 0 < restrict R L' C := by unfold restrict; positivity
  have ht : 2*(L':ℝ)*C*restrict R L' C ≤ 1 := by
    have hh : 0 < (2:ℝ)*L'*C+1 := by positivity
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ (2:ℝ)*L'*C)).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (inv_nonneg.mpr hh.le)).trans_eq (mul_inv_cancel₀ hh.ne')
  exact ⟨⟨c,M,N₀,d,E,H,L',restrict R L' C,C,F+1,hM,hN,hd,hE,h₁.rows,hp,hC,ht,by positivity⟩,
    δ,h₀,h₁,rfl,rfl,rfl,rfl,rfl,min_le_left _ _,rfl,rfl⟩

end Rates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
