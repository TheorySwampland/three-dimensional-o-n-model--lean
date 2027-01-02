module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Fixed.Resolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same physical sensor and enlarged cylinder are used for every annulus. The spin estimate and the residual share a lower wall threshold. -/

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

structure Context (ν : ProbabilityMeasure (SpinConfiguration 2)) (hc : Meet.Mixing.Interior K)
    (P : Sensor A 0 L) (Q : Model (↥(domain m j) → A))
    (N n₀ k : ℕ) (r η M D : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  repeated : Repeated L P.read
  measured : Measured P ν Q
  passive : Relay.Restore.Passive hc P j (TreeJet.Transfer.ring free).choose
  resolution : Relay.Relative.Resolution ν j N n₀ (TreeJet.Transfer.ring free).choose
  passage : Transferable K (TreeJet.Layout.budget m N) j k r (1/2) η Q
  small : exp (-((j:ℝ)^2)) ≤ η
  positive : 0 ≤ r
  forward : TreeJet.Forward ν M
  factor : 0 ≤ D
  threshold : 1 ≤ n₀
  saving : ∀ n ≥ n₀, ∀ u : ℕ, 10*n ≤ u →
    ∀ θ : ℝ, Real.sqrt ((n:ℝ)/u) ≤ θ → decay ν n u D θ

variable (a : Context ν hc P Q N n₀ k r η M D)
include a

omit [Nonempty A] in
theorem Context.nonneg : 0 ≤ η := (exp_pos _).le.trans a.small

set_option maxHeartbeats 1500000 in
theorem Context.region (ht : 1 ≤ t) (hd : n₀ ≤ d)
    (u : Placed m N j (level d t i) p) (v : Placed m N j (level d t (i+1)) p) :
    Region ν Q (u.sample hc) (v.sample hc) P (center 0 L p) (width L * level d t i)
      (middle (width L * level d t i) t) (width L * level d t (i+1)) M D (t:ℝ)⁻¹ η := by
  have hn : n₀ ≤ width L * level d t i :=
    (hd.trans (first ht d i)).trans (Nat.le_mul_of_pos_left _ (width_pos L))
  have hh := a.threshold.trans hn
  obtain ⟨hgap,hθ⟩ := spacing ht hh
  have hu : middle (width L * level d t i) t ≤ width L * level d t (i+1) := by
    rw [wall]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have hm := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10)) hgap
  refine ⟨a.free,a.measured,a.forward,hh,hm,hu,u.housed hc P (by omega),
    v.remote hc P (remote L d t i),?_,a.saving _ hn _ hgap _ hθ,a.factor,
    by positivity,inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr ht)⟩
  have he := a.resolution hc P Q a.repeated a.measured a.passive v
    (by omega : 3*(width L*level d t (i+1)) ≤ 4*(width L*level d t (i+1)))
    (hn.trans (hm.trans hu)) (u.previous v hc (distinct ht d i)).uses
  exact fun n h f hf => (he n h f hf).trans a.small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
