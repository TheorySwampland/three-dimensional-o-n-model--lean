module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the final centered report at radius one. The same output carries both the exterior comparison and the saved first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Critical MeasureTheory NonGaussian Filter Finset Real WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Relay.Layout (Placed domain)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m N L j d t k i n₀ : ℕ} {p : Site}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {P : Sensor A 0 L}
    {Q : Model (↥(domain m j) → A)} {r η M D E B W : ℝ}

variable {s : ℕ} {ε G Z h R : ℝ}
    {X : (↥(domain m j) → A) → Direction} {I : Type} [Fintype I]
    {Y : Kernel (↥(domain m j) → A) I} {f : I → Direction}
local notation "r₀" => Arm.test ε k s
local notation "η₀" => exp (-demand k G Z B*s)
local notation "H₀" => budget M D k^(k+1)
local notation "V₀" => TreeJet.Layout.inner m (j^N) d p

def panel (hc : Meet.Mixing.Interior K) (P : Sensor A 0 L)
    (u : Placed m N j d p) : Relay.Panel (↥(domain m j) → A) where
  I := Entry.Output A (TreeJet.Layout.report m (j^N) d p)
  region := ↑(TreeJet.Layout.outer m (j^N) d p)
  kernel := u.sample hc
  charge := (u.sample hc).reference P (center 0 L p) (width L*d) (width L*d)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem Context.output (a : Context ν hc P Q N n₀ k r₀ η₀ M D)
    (hε : 0 < ε) (hG : 0 ≤ G) (hZ : 0 ≤ Z) (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hp : 800*(H₀+1) ≤ exp (ε*s)) (hq : exp (ε*s) ≤ exp s)
    (u : Placed m N j d p) (v : Placed m N j (level d t (k+1)) p)
    (hd : n₀ ≤ d) (ht : 1 ≤ t) (ht' : (t:ℝ) ≤ exp (G*s))
    (hg : 0 ≤ h) (hs : (t:ℝ)⁻¹ ≤ 200*h)
    (hY : Entry.Bundle K j (j*Entry.cost N j) ↑V₀ Y)
    (g : Prediction Q k r₀ ↑V₀ Y X f (exp (B*s)) η₀)
    (hf : ∀ o, testNorm k r₀ (f o) ≤ W) :
    ∃ u₀ : Direction, Relay.Trace.Output Q (panel hc P v) k 1 1 (X - fun _ => u₀)
      (exp ((B+2)*s)) (exp (-Z*s)) (exp (2*ε*s)*W*h) := by
  have hb : 0 ≤ budget M D k :=
    le_trans (by norm_num : (0:ℝ) ≤ 6) (budget_base a.forward.1 a.factor k)
  have hH : 0 ≤ H₀ := pow_nonneg hb _
  have h₃ : 3 ≤ exp s := by linarith only [hH,hp,hq]
  obtain ⟨u₀,w,hw,hm⟩ := a.finish u v ht hd (zero_le_one.trans hW) hY g hf
    (stride_price hZ h₃ ht ht')
  have hx : Relay.Trace.Output Q (panel hc P v) k r₀ 1 (X - fun _ => u₀)
      (H₀*(3*exp (B*s))) (η₀+η₀*exp (B*s) + η₀*(H₀*(3*exp (B*s))))
      (H₀*((t:ℝ)⁻¹*(3*W)+(t:ℝ)⁻¹)) :=
    ⟨w,hw,by rw [one_mul]; exact hm⟩
  exact ⟨u₀,(hx.unit zero_le_one hε).mono (cap hH hp hq B)
    (error hG hB hH hp hq k Z) (mass hH hW hp hg hs)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
