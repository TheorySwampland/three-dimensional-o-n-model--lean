module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use a single table on the enlarged domain for the two predictions and their formal pairing. The precision is fixed uniformly in both positions and radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Critical NonGaussian MeasureTheory Finset WordJet TreeJet Reference Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Relay.Layout (Placed domain)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m C : ℕ} {K : Channel (width m) A}
    {l : Filter ℕ} {T : ℕ → ℕ} {U : ℤ → Reference.Expansion ℕ A X}
    {ε H : ℝ}

def Settled (ν : ProbabilityMeasure (SpinConfiguration 2)) (hc : Meet.Mixing.Interior K)
    (C N j k : ℕ) (ε H M : ℝ) (Q : Model (↥(domain m (C*j)) → A)) : Prop :=
  ∀ {L : ℕ} (P : Sensor A 0 L), Measured P ν Q →
    ∀ {d t : ℕ} {p q : Site} (u : Placed m N (C*j) d p) (v : Placed m N (C*j) t q),
    4*((d:ℝ)+t) < ‖p-q‖ →
    ∀ {f : Entry.Output A (TreeJet.Layout.report m ((C*j)^N) d p) → Direction}
      {g : Entry.Output A (TreeJet.Layout.report m ((C*j)^N) t q) → Direction}
      {Y Z : (↥(domain m (C*j)) → A) → Direction},
    Prediction Q k 1 ↑(TreeJet.Layout.outer m ((C*j)^N) d p) (u.sample hc) Y f
      (exp (H*j)) (exp (-(M+2*H+2)*j)) →
    Prediction Q k 1 ↑(TreeJet.Layout.outer m ((C*j)^N) t q) (v.sample hc) Z g
      (exp (H*j)) (exp (-(M+2*H+2)*j)) →
    testNorm k 1 (Q.law (Y * Z)) ≤
      exp (ε*j) * (((u.sample hc).reference P (center 0 L p) (width L*d) (width L*d)).mass k 1 f *
        ((v.sample hc).reference P (center 0 L q) (width L*t) (width L*t)).mass k 1 g) + exp (-M*j)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem settle {j N k : ℕ} {B M : ℝ} {Q : Model (↥(domain m (C*j)) → A)}
    (hc : Meet.Mixing.Interior K) (hpair : TwoBox ν B)
    (hv : StableLaw K (TreeJet.Layout.budget m N) (C*j) k 1
      (exp (ε/2*j)) (exp (-(M+2*H+2)*j)) Q)
    (hδ : (1+exp (ε/2*j))*B ≤ exp (ε*j)) (hH : 0 ≤ H) (hj : 1 ≤ j) :
    Settled ν hc C N j k ε H M Q := by
  intro L P hP d t p q u v hd f g Y Z hy hz
  have ht := terminal hc hpair hP le_rfl hv (exp_pos _).le u v hd hy hz
  rw [← mul_assoc (1 + _) B] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right hδ
    (mul_nonneg (Scalar.Charge.mass_pos ..) (Scalar.Charge.mass_pos ..)))
    (payment hH M hj))

def Available (ν : ProbabilityMeasure (SpinConfiguration 2)) (hc : Meet.Mixing.Interior K)
    (U : ℤ → Reference.Expansion ℕ A X) (C N s j k : ℕ) (ε H M : ℝ) : Prop :=
  ∀ hb : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
    Settled ν hc C N j k ε H M (TreeJet.table (U := U) hb (domain m (C*j)) x)

theorem result (hν : IsFreeBoundaryState betaChi ν)
    (h : Production l T K U) (hc : Meet.Mixing.Interior K) (hC : 1 ≤ C)
    (N k : ℕ) (hε : 0 < ε) (hH : 0 ≤ H) (M : ℝ) :
    ∀ᶠ a in late l T, Available ν hc U C N a.1 a.2 k ε H M := by
  obtain ⟨B,hB,hpair⟩ := two_box hν
  let D := TreeJet.Layout.budget m N
  have hs := stable h (Lag.Endcap.Domain.budget D C) k (half_pos hε) (M+2*H+2)
  filter_upwards [hs,late_high.eventually_ge_atTop C,late_high.eventually (factor hε hB)]
    with a ha hj hδ hb x hx
  have hD : domain m (C*a.2) ⊆ box ⌈exp (D*((C*a.2:ℕ):ℝ))⌉₊ :=
    Relay.Layout.domain_bound (m := m) (N := N) le_rfl
  intro L P₀ hP₀ d t p q u v hd f g Y Z hy hz
  refine settle (K := K) (N := N) (j := a.2) (C := C) (M := M) (k := k)
    hc hpair ?_ hδ hH (hC.trans hj) P₀ hP₀ u v hd hy hz
  intro I _ P n hn hP
  exact Lag.Endcap.Domain.stability (B := D) hC hj
    (ha hb x hx (domain m (C*a.2)) (hD.trans (Lag.Endcap.Domain.window ..))) hn hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
