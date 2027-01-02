module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Conclusion

/-! Compare every measured stopping layer, at center zero, to the unprojected magnetic field with the original charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Certificate Resolution Accuracy)
open Relay.Clock (Fund Budget OnTime)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i L n₀ D l k P s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {θ A₀ C b₀ ε G Z D₀ M σ β χ H A₂ τ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ}
    {α : Sensor A 0 L}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x y : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {hp : ‖(0:Site)‖ ≤ width m} {t : Budget a.u k l M σ} {hj : 1 ≤ j}


open Recovery.Letter (Word)
open Relay.Record (Row signal)
open TreeJet (Baseline Consistent table)
open Lag.Axis (scale field)
open PowerSeries (coeff)

local notation "r₀" => scale F (0+n*F.long) j
variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A]
    {h : Context K N j B n 0 R ρ F b ε (Lag.Axis.scale F (0+n*F.long) j)} {hU : Baseline E s (-(j:ℤ))}
    {q₁ q₀ : Letters A} {f₁ : ℕ → Readout A Direction m N j ρ} {g₁ : ℕ → Readout A ℝ m N j ρ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}

local notation "Q₀" => table (U := E) (s := s) (n := -(j:ℤ)) hU (Layout.domain m j) x
local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => h.system Q₀ f₁ g₁
local notation "X₀" => signal h Q₀ k σ (V s j x y)
local notation "Y₀" => field F b (fun s j u => Lag.insertMarked lab E s j u (V s j)) s x y

theorem readback (c : Certificate d₀ hν h α Q₀ (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hrow : ∀ i, ∀ hi : i ≤ n, ∃ u : Row (Live.half a) hν h hi hp α Q₀ lab E s x
      k P Z G β σ H A₂ τ (g i), u.fine = f₁ i ∧ u.child = g₁ i ∧
        Restore.Terminal.Exact h hi hp Q₀ lab q₁ q₀ u.child u.parent)
    (hc : Consistent E s (-(j:ℤ))) (hH : 0 ≤ H) (hσ : 0 < σ)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q₀)
    (ha : Record.Permit a m j σ H A₂) (hv : ∀ i ≤ n, (B:ℝ)^i*(r₀).val ≤ (width m:ℝ)^j)
    (ht : Epoch.Returns Q₀ k (V s j x y) σ (1+a.u.l*H) (Record.accuracy m σ)) :
    Compared S₀ B (r₀).val X₀ n j k F Y₀ := by
  intro i hi z o ho
  obtain ⟨u,hf,hg,_⟩ := hrow i hi
  have hr : |coeff o ((S₀).column B (r₀).val X₀ i z) -
      Record.amount h hi hp Q₀ lab E s x (V s j x y) z true o| ≤ exp (-1*j) :=
    Era.recovered (X := X) (x := x) (E := E) (a := Live.half a)
      (h := h) (hp := hp) (hi := hi) (g := g) (f₁ := f₁) (g₁ := g₁) (e := e)
      (D := D) (t := t) (hj := hj) u c hf hg hH hσ hs
      ⟨ha.growth,ha.paid,ha.small⟩ (hv i hi) (V s j x y) ht z o ho
  rw [Lag.Cross.fine h hi hp h.plan.ratio hU hc lab V x y z o] at hr
  have he := Lag.Band.level_eq F 0 j n ⟨i,Nat.lt_succ_of_le hi⟩
  change Layout.level F.ratio r₀ i = Lag.Axis.scale F (0+(n-i)*F.long) j at he
  rw [zero_add ((n-i)*F.long)] at he
  rw [he] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
