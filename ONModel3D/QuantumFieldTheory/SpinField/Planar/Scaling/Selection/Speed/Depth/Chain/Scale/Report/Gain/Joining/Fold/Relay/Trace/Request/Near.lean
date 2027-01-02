module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Delivery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Conclusion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Use the unshifted field at depths below the physical one for every prescribed near ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request

open Critical MeasureTheory NonGaussian Filter Real WordJet TreeJet
open Reference (Channel Letters Expansion)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Relay.Layout (Placed domain)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ}
    {K : Channel (width m) (A × Tag.Bits)}

open Network
open Network.Flow.Mark (Book)
open Fold.Lag.Axis (observable)
open Fold.Lag (insertMarked)
variable {κ : Type} [Fintype κ] {b : Book κ} {F : Flow.Frame κ}
    {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {hν : IsFreeBoundaryState betaChi ν} {l : Filter ℕ} {T T₀ : ℕ → ℕ}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X} {lab : Fin 2 → (A × Tag.Bits) → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}

open Asymptotics
open Fold.Lag.Band (Secured Started)

set_option maxHeartbeats 2100000
set_option maxRecDepth 6144

theorem near (h : Delivery hν ψ e ξ τ hc β q l T U V F b lab)
    (hs : ∀ k, Secured l T (Fold.Lag.Axis.field F b
      (fun s j a => insertMarked lab U s j a (V s j))) F k)
    (ha : ∀ k K, 1 ≤ K → Started l T (Fold.Lag.Axis.field F b
      (fun s j a => insertMarked lab U s j a (V s j))) F K k)
    (hsmall : (fun s => (T₀ s:ℝ)) =o[l] fun s => (T s:ℝ))
    (hle : ∀ᶠ s in l, T₀ s ≤ T s) :
    Claim hν ψ e ξ τ hc β q l T₀ U V := by
  intro k
  obtain ⟨N₀,hN₀,hw⟩ := h k
  refine ⟨N₀,hN₀,?_⟩
  intro N hN C hC ε hε
  obtain ⟨H,hH,hr⟩ := hw N hN
  refine ⟨gain ε,gain_pos hε,?_⟩
  intro σ hσ
  refine ⟨H*C,one_le_mul_of_one_le_of_one_le hH (Nat.one_le_cast.mpr hC),?_⟩
  intro M hM L₀
  obtain ⟨K₀,_,hall⟩ := Era.all_rungs (hs k) (ha k) (half_pos (gain_pos hε))
  let D := max K₀ (4*N+9)
  obtain ⟨ht,hroom⟩ := narrow hsmall hle hC
  filter_upwards [hroom,ht.eventually hall,
    ht.eventually (hr C hC ε hε σ hσ M hM L₀ D (le_max_right ..))] with z hz hy hu
  refine hu hz z.2 le_rfl (Nat.le_mul_of_pos_left _ hC) ?_
  intro x hx y hy' i n hcut q z' o ho
  rw [← half hC]
  exact hy x hx y hy' D (le_max_left ..) i n hcut q z' o ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request
end
