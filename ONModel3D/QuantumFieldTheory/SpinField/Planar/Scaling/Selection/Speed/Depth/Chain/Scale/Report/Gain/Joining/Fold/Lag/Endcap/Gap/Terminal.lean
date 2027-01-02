module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Output
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fit the terminal wall inside the distance to the insertion. Both the beginning and the end stay in the same enlarged domain. -/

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

def Reaches (hc : Meet.Mixing.Interior K) (P : Sensor A 0 L)
    (Q : Model (↥(domain m j) → A)) (N k : ℕ) (p : Site)
    (h H E W : ℝ) (X : (↥(domain m j) → A) → Direction) :=
  ∃ d : ℕ, 16*(d:ℝ) ≤ h ∧ ∃ u : Placed m N j d p, ∃ u₀ : Direction,
    Relay.Trace.Output Q (panel hc P u) k 1 1 (X - fun _ => u₀) H E W

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem Context.terminal (a : Context ν hc P Q N n₀ k r₀ η₀ M D)
    (hε : 0 < ε) (hG : 0 ≤ G) (hZ : 0 ≤ Z) (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hp : 800*(H₀+1) ≤ exp (ε*s)) (hq : exp (ε*s) ≤ exp s)
    (u : Placed m N j d p) (hd : n₀ ≤ d) (hR : 1 ≤ R) (hsize : (d:ℝ) ≤ R)
    (hfar : (200:ℝ)^(2*(k+1))*R ≤ h) (hpos : h ≤ exp (G*s))
    (hbox : ‖p‖ + h ≤ Relay.Layout.size m j)
    (hY : Entry.Bundle K j (j*Entry.cost N j) ↑V₀ Y)
    (g : Prediction Q k r₀ ↑V₀ Y X f (exp (B*s)) η₀)
    (hf : ∀ o, testNorm k r₀ (f o) ≤ W) :
    Reaches hc P Q N k p h (exp ((B+2)*s)) (exp (-Z*s))
      (exp (2*ε*s)*W*(R/h)^exponent k) X := by
  obtain ⟨t,ht,ht',hl,hs⟩ := fit hR hsize hfar
  have hv : (level d t (k+1):ℝ) ≤ h :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 16)).trans hl
  have v := placed ht u ((add_le_add le_rfl hv).trans hbox) le_rfl
  have hh : 0 ≤ h := (Nat.cast_nonneg _).trans hv
  have hr := zero_le_one.trans hR
  exact ⟨_,hl,v,a.output hε hG hZ hB hW hp hq u v hd ht (ht'.trans hpos)
    (by positivity) hs hY g hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
