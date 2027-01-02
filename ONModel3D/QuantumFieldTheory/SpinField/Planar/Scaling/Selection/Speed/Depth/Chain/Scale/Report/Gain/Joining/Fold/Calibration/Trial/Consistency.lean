module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin.Consistent

/-! Use the same least support in the measured proxy and the actual conditional comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Acceleration.Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


open Finset Metric Turn.Draw.Local
open Acceleration.Scalar (Hull)
open Acceleration.Register (Packet)
open Translation.Packet (labels packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable (Y : Panel X₀ z g o hp curve M P D)
    (Z : Stack.Window (Start.Transfer.RealArc.sample X₀.F X₀.o η curve))
    {ρ ε : ℝ}


open Reference
open Recovery.Letter (Word)
open Real (exp)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (c : Inputs o) (base : Letters (Word A m)) {D₀ : ℕ} {τ : ℝ}
    (J : ℕ → ∀ S : Finset Site, (↥S → Word A m) → ℂ → Finset Site → ℂ)

local notation "T₀" => Y.cut c base D₀ 1
local notation "G" => fun N => charged Y Z c (Translation.Tilt.zone (T₀ N)) (D₀*N)
local notation "err" => fun N S w => Translation.Interior.Pin.gap (T₀ N) (G N) (J N S) w

set_option maxHeartbeats 2400000 in
theorem consistent {K δ₀ : ℝ} (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hε : 0 < ε) (he : ε ≤ Z.radius) (hr : ε ≤ ρ) (hs : ρ < Y.disk) (hD : 0 < D₀)
    (hd : ∀ N, (T₀ N).Disk δ₀ K)
    (hmark : ∀ p : ℕ, ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 8*n ≤ N →
      ∀ S ⊆ Translation.window n, S.card ≤ p → ∀ w, Local 0 (T₀ N).zone (J N S w))
    (haxis : ∀ S : Finset Site, ∀ w : ↥S → Word A m,
      Tendsto (fun N => (err N S w τ).re) atTop (𝓝 0))
    (hc : ∀ p k : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 8*n ≤ N → ∀ S ⊆ Translation.window n, S.card ≤ p → ∀ w,
      ∀ i ≤ k, |jet (err N S w) i| ≤ C * exp (-c*N)) :
    Translation.Interior.Consistent (Proxy.reading T₀ G (pin_table T₀ J)) T₀ τ := by
  refine Translation.Interior.Pin.consistent (U := T₀) (S := G) (R := J) Proxy.least Proxy.least_reads
    Proxy.least_subset (fun _ _ => rfl) hd ?_ ?_ haxis ?_
  · exact .of_forall fun N n hn => measured_subset g.geometry
      ((show n ≤ N by omega).trans (Nat.le_mul_of_pos_left N hD))
  · refine .of_forall fun N => ⟨charged_regular Y Z c _ _ he hr hs (mem_ball_self hε),?_⟩
    rw [charged_total Y Z c _ _ h₀ ha]
    exact one_ne_zero
  intro p k
  obtain ⟨E,d,hE,hd',hh⟩ := hc p k
  refine ⟨E,d,hE,hd',?_⟩
  filter_upwards [hmark p,hh] with N hu hv n hn S hS hp w
  exact ⟨hu n hn S hS hp w,hv n hn S hS hp w⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
