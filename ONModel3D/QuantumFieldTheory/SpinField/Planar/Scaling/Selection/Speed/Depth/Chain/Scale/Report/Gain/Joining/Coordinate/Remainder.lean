module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact vanishing of the panel readings annihilates every physical
eigen-observation of degree at most three. Use geometric damping on
the resulting remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Equator.Rigid (normalizedLaw normalizedKernel)
open Selection.Letter.Packet.Field (Model)
open Letter.Packet.Field.Model (ball)
open Letter.Packet.Field.Annulus.Symmetry (fixed fixedEigen mem_eigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Joining.Lifting (Frame)
open Joining.Lifting.Lattice (base)
open Carrier.Balance (FixedOn)
open Carrier.Spin.Signal (Observes)
open Packet.Scene (word expand_word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n N a : ℕ} {v : Model Q Δ m A} {d C : ℝ} {G : Reference.Source}
    {E : Submodule ℝ (space Q Δ)} {V : Hilbert v.q}

open Network.Eliminate (low)
open Network.Flow.Cut (Combination)
open Spherical.Permutation (sector)
open Letter.Packet.Field.Low (Outer band)
open NonGaussian (betaChi)
open Joining.Lifting.Change (Chart)

variable [FiniteDimensional ℝ (ground v p)] {f : Fin N → Combination}
    (he : low Q Δ p = low Q Δ 3) (hg : Reference.Generates G (normalizedLaw Q))
    (r : Spherical.Rank.Chart (ground v p) f C)

local notation "h₀" => ground_three v he
local notation "M₀" => read (actual v) (physical v) hg (ground_three v he) r.coord

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
theorem ground_kernel (ho : Outer v) (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ, ∃ d > (0:ℝ), ∃ B ≥ (0:ℝ), Damps (base v) M₀ k a d B := by
  obtain ⟨a,d,hd,ht⟩ := Lifting.Lattice.geometric v ho
  obtain ⟨B,hB,hb⟩ := ht k hk
  refine ⟨a,d,hd,B,hB,?_⟩
  intro f j n P b u hu h₁ h₂ h₃ h₄
  have hm := agreement ho h₀ (ground_fixed v p) r.coord hg u (congrFun hu)
    (ground_project v he hg)
  have ha : Damps (base v) M₀ k a d B := by
    refine Damps.of_estimate ?_
    intro l V hv hl hz
    exact hb l V hv hl (hm.zero hv hl (by rw [hu]; exact hz))
  exact ha u hu h₁ h₂ h₃ h₄

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ground_bound (ho : Outer v) (hC : 0 < C) (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ, ∃ d > (0:ℝ), ∃ B > (0:ℝ), LocalBound (base v) M₀ k a d B := by
  have hc := chart_bound (signedBase v) (physical v) hg h₀ r hC.le (by norm_num : (3:ℝ) ≤ (↑(3:ℕ) : ℝ))
  obtain ⟨n,t,ht,E,_,h₂⟩ := ground_kernel he hg r ho 2 le_rfl
  obtain ⟨j,d,hd,P,_,hj⟩ := ground_kernel he hg r ho k hk
  have h₁ : 0 < C * 2^3 := by positivity
  exact ⟨_,_,lt_min ht hd,_,h₁.trans_le (le_max_left _ (max E P)),localBound hc h₂ hj h₁.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
