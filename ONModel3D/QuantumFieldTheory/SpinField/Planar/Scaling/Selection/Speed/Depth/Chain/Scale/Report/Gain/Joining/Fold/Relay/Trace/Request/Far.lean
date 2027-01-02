module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Delivery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Convert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Conclusion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! At a distant center, use the enlarged depth for the arm but keep the physical insertions and the true observed table at the original layer. -/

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
variable {κ : Type} {b : Book κ} {F : Flow.Frame κ}
    {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {hν : IsFreeBoundaryState betaChi ν} {l : Filter ℕ} {T : ℕ → ℕ} {w : ℕ → ℝ}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X} {lab : Fin 2 → (A × Tag.Bits) → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}

open Fold.Lag.Band (Cut rung)

set_option maxHeartbeats 2100000
set_option maxRecDepth 6144

theorem far (h : Delivery hν ψ e ξ τ hc β q l T U V F b lab)
    (hm : 1 < width m) (hw : Meet.PositiveScale l w)
    (hr : ∀ D, ∀ᶠ s in l, Meet.depth w D s ≤ T s)
    (hlevels : ∀ {c D : ℕ}, 1 ≤ c → 1 ≤ D → ∀ k : ℕ, ∀ {ε : ℝ}, 0 < ε →
      ∃ K ≥ 1, ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
        ∀ B ≥ K, ∀ i n, Cut F B (c*Meet.depth w D s) i n → ∀ q : Fin (n+1), ∀ z o, o ≤ k →
        |observable b (fun s j a => insertMarked lab U s j a (V s j)) s (Meet.depth w D s)
          (Fold.Lag.Axis.scale F (rung F i n q) (c*Meet.depth w D s)) z x y o| ≤ exp (ε*Meet.depth w D s)) :
    Lag.Endcap.Projection.Half hν hc l w U V := by
  intro k G _
  obtain ⟨N₀,hN₀,hm'⟩ := h k
  refine ⟨N₀,?_⟩
  intro N hN ε hε
  obtain ⟨H,hH,hrec⟩ := hm' N hN
  have h₁ := half_pos hε.1
  have h₂ := gain_pos h₁
  filter_upwards [multiples hm G] with C hC
  refine ⟨gain (ε/2),h₂,H*C,mul_nonneg (zero_le_one.trans hH) (Nat.cast_nonneg _),?_⟩
  intro M hM D hD
  obtain ⟨hvisit,hroom⟩ := visiting hw hr hD C
  have hj := Whitney.Read.depth_top hw hD
  obtain ⟨K₀,_,hall⟩ := hlevels hC.1 hD k (half_pos h₂)
  let B := max K₀ (4*N+9)
  have hit := hrec C hC.1 _ h₁ _ ⟨h₂,le_rfl⟩ M hM 0 B (le_max_right ..)
  filter_upwards [hroom,hvisit.eventually hit,hall,
    hj.eventually (remote hm (by omega : 1 ≤ N) hC.1 hC.2),
    hj.eventually (Clock.large h₁ ((16:ℝ)^3))]
    with s hz hu hy hplace hh
  let j := Meet.depth w D s
  have hprices : Prices F b lab U V s j (C*j) C k B (ε/2) := by
    intro x hx y hy' i n hcut q z o ho
    rw [← half hC.1]
    exact hy x hx y hy' B (le_max_left ..) i n hcut q z o ho
  obtain ⟨L,_,P,hP,hpass,hread⟩ := hu hz _ (Nat.le_mul_of_pos_left _ hC.1) le_rfl hprices
  intro j' S hb x y hx hy' p hlo hhi hv
  obtain ⟨d,hd,hd',hmin,hmax,v⟩ := hplace p hlo hhi
  obtain ⟨hQ,h₀⟩ := hread hb x hx
  exact convert_reading hP.repeated hQ hpass hh hd hd' (h₀ y hy' p d hmin hmax v hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request
end
