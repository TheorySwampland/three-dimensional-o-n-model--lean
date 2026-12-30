module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Conditional
public import UniqueCFT.Entropy.WordPurifies
public import UniqueCFT.Entropy.WordVacuum
import Mathlib.Tactic.Linarith

/-! Duality of the two conditional charges in a pure vector state.
The cyclic reserves for the finite matrix approximations are taken
in a fixed vacuum. Neither cyclicity nor recovery is needed for the
vector being measured. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {x Ω : H} {P Q X Y B N : VonNeumannAlgebra H}

def delta (x : H) (P X Y : VonNeumannAlgebra H) :=
  chargeAt x P (join P Y) X

private theorem reflect_le (v : Vacuum Ω) (hx : ‖x‖ = 1)
    (h : (spatialGain Ω).test X) (a : Form.Triple P Y X) (b : Form.Triple Q Y X)
    (hu : cap (join P Y) X = Q) (hv : cap P X = join Q Y) :
    delta x Q X Y ≤ delta x P X Y := by
  rcases h with hf | hs
  · obtain ⟨c,hc⟩ := purifies hx hf
    have he : change x X Q (join Q Y) = change x X P (join P Y) := by
      have h₁ := hc P a.py
      have h₂ := hc _ a.apart
      rw [hu] at h₂
      rw [hv] at h₁
      unfold change
      congr 1
      linarith only [h₁,h₂]
    have ht : Matrices atTop (fun _ : ℕ => X) X := by
      refine ⟨fun _ => hf,fun _ => le_rfl,?_⟩
      intro Z hz
      exact ⟨fun _ => Z,‖Z‖,fun _ => hz,fun _ => le_rfl,
        fun _ => ⟨tendsto_const_nhds,tendsto_const_nhds⟩⟩
    rw [delta,tendsto_nhds_unique (b.base.arm_tendsto hx b.left ht b.px b.py b.xy)
      tendsto_const_nhds,he]
    exact change_le hf le_rfl _ _ _
  obtain ⟨s⟩ := hs
  refine le_of_tendsto (b.base.arm_tendsto hx b.left s.matrix b.px b.py b.xy)
    (Eventually.of_forall fun n => ?_)
  let F := s.seq n
  let L := meet X F.commutant
  have hl : Approximable L := s.relative v.recovery v.modular n
  have hf : Factor F := s.matrix.factor n
  have hfx : F ≤ X := s.matrix.subset n
  have hlx : L ≤ X := (le_meet.mp le_rfl).1
  have hlf : Apart L F := (le_meet.mp le_rfl).2
  have e := a.base.arm_split hx a.left hl hf.approximable a.px (a.py.mono le_rfl hlx)
    (a.py.mono le_rfl hfx) (a.xy.mono le_rfl hlx) (a.xy.mono le_rfl hfx) hlf
  rw [show join L F = X from hf.join_relative hfx,join_assoc P L Y,join_comm L Y,
    ← join_assoc] at e
  rw [← hv,← hu,Purifies.change_exterior (purifies hx) hf hfx a.py a.apart,delta,e]
  exact le_add_left (change_le hf le_rfl _ _ _)

theorem reflect (v : Vacuum Ω) (hx : ‖x‖ = 1)
    (h : (spatialGain Ω).test X) (a : Form.Triple P Y X) (b : Form.Triple Q Y X)
    (hu : cap (join P Y) X = Q) (hv : cap P X = join Q Y)
    (hw : cap (join Q Y) X = P) (hz : cap Q X = join P Y) :
    delta x P X Y = delta x Q X Y :=
  le_antisymm (reflect_le v hx h b a hw hz) (reflect_le v hx h a b hu hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity
