module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Packed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine the simultaneous two-box estimate with the centered annular chain. The resulting coefficient bound is uniform over all admissible packed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection

open Critical MeasureTheory NonGaussian Filter Finset Real WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Relay.Layout (Placed domain)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m N L j C k : ℕ} {c : Site}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}

variable [Nonempty A]
    {hν : IsFreeBoundaryState betaChi ν}
    {Q : Model (↥(domain m (C*j)) → A)}
    {X F : (↥(domain m (C*j)) → A) → Direction}
    {G H M B D W ε R : ℝ} {n₀ : ℕ}

variable {A₀ Y : ℝ}
local notation "H₀" => Gap.budget D Y k^(k+1)
local notation "η₀" => exp (-Gap.demand k G (M+2*H+2) B*j)

def Supports (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hc : Meet.Mixing.Interior K) (Q : Model (↥(domain m (C*j)) → A))
    (N n₀ k : ℕ) (ε η D Y : ℝ) :=
  ∀ {L : ℕ} (P : Sensor A 0 L), Repeated L P.read → Measured P ν Q →
    ∀ hν : IsFreeBoundaryState betaChi ν,
    Relay.Restore.Passive hc P (C*j) (TreeJet.Transfer.ring hν).choose →
    Gap.Context ν hc P Q N n₀ k (Arm.test ε k j) η D Y

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem estimate {d : ℕ}
    (hε : 0 < ε) (hG : 0 ≤ G) (hM : 0 ≤ M) (hB : 0 ≤ B) (hH : B+2 ≤ H)
    (hZ : A₀ ≤ H) (hW : 1 ≤ W)
    (hb : 800*(H₀+1) ≤ exp (ε*j)) (hu : exp (ε*j) ≤ exp j)
    (hp : Density.Pairing.Settled ν hc C N j k ε H M Q)
    (ha : Supports (C := C) (j := j) ν hc Q N n₀ k ε η₀ D Y)
    (u : Placed m N (C*j) d 0) (hd : n₀ ≤ d)
    (hR : 1 ≤ R) (hsize : (d:ℝ) ≤ R)
    (hgate : 16*(d:ℝ) ≤ ‖c‖)
    (hpos : ‖c‖ ≤ exp (G*j)) (hbox : ‖c‖ ≤ Relay.Layout.size m (C*j))
    (hz : Reading (C := C) (j := j) hν hc Q N k c ε A₀ (M+2*H+2) (Relay.center Q F))
    (hx : Locality.Packed K Q (C*j) N k (Arm.test ε k j)
      ↑(TreeJet.Layout.inner m ((C*j)^N) d 0) X (exp (B*j)) η₀ W) :
    testNorm k 1 (Q.law (X * Relay.center Q F)) ≤
      exp (4*ε*j)*W*(‖c‖^3)⁻¹*(R/‖c‖)^Gap.exponent k + exp (-M*j) := by
  obtain ⟨L,P,hr,hq,hpass,e,he,v,g,hg,hm⟩ := hz
  have h := ha P hr hq hν hpass
  obtain ⟨I,hI,T,f,⟨bundle⟩,hT,hf⟩ := hx
  have ht := h.reach hε hG (by linarith only [hM,hB,hH]) hB hW hb hu u hd hR hsize
    hgate hpos (by rw [norm_zero,zero_add]; exact hbox) bundle hT hf
  have hc' : 0 < ‖c‖ := (mul_pos (by norm_num : (0:ℝ) < 16)
    (Nat.cast_pos.mpr (h.threshold.trans hd))).trans_le hgate
  have hv := hg.mono (Set.Subset.refl _)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg (α := ℝ) j))) le_rfl
  refine (together hp hq hc' he v hv hm ht hH).trans_eq ?_
  rw [show 4*ε*j = ε*j+2*ε*j+ε*j by ring,exp_add,exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection
end
