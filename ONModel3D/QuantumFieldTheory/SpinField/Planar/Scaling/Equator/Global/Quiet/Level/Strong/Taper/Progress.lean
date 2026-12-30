module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Bar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Compare

/-! Price successive additions to a moving opening. At each step
the old opening is the condition, the added slab is measured and
the remote test stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}

open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net

open Strong.Opening (open_matrix)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt_le_of_interval join_le)

variable [TopologicalSpace.SeparableSpace H]

def score (x : H) (M : Set ℂ → VonNeumannAlgebra H) (p t e a r : ℝ) :=
  chargeAt x (left M p (-12)) (M (shown p e a r)) (M (observer p t))

theorem progress (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hx : Vacuum x)
    (hp : p ∈ Chord.small) (he : |e| = 1) (h : r ≤ v) :
    score x 𝓜 p t e a v ≤ score x 𝓜 p t e a r +
      chargeAt x (𝓜 (shown p e a r)) (join (𝓜 (shown p e a r)) (𝓜 (observer p t)))
        (𝓜 (slab p e r v)) := by
  have hm := m.planar
  have hf := family m hr hp
  have hZ : IsOpen (observer p t) := hf.open_reserve
  have hz : Apart (𝓜 (Chord.cap p 12)) (𝓜 (observer p t)) := hm.locality hf.reserve_disjoint
  have ha : Apart (𝓜 (shown p e a r)) (𝓜 (observer p t)) := hz.mono
    (hm.isotone inter_subset_left) le_rfl
  have hb : Apart (𝓜 (slab p e r v)) (𝓜 (observer p t)) := hz.mono
    (hm.isotone (inter_subset_left.trans sdiff_subset)) le_rfl
  have hc := open_matrix hm (planeNet_openLimit _) hZ
  have hl : left 𝓜 p (-12) ≤ 𝓜 (shown p e a r) := hm.isotone base_le
  have hu := hm.isotone (shown_mono p e a h)
  have hd := hz.mono (hm.isotone (show shown p e a v ⊆ Chord.cap p 12
    from inter_subset_left)) le_rfl
  rw [score,score,Strong.Opening.chain hx hc hl hu hd]
  refine add_le_add le_rfl ?_
  have ho := open_matrix hm (planeNet_openLimit G.net) (slab_open p e r v)
  have hi := hm.locality (slab_inter (a := a) (p := p) (e := e) (r := r) (v := v))
  rw [Strong.Opening.flip hx hc ho ha.symm hb.symm hi]
  exact chargeAt_le_of_interval hx.unit le_rfl (slab_cover m hr hp he) ha (ha.join_left hb)

theorem finish (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hx : Vacuum x)
    (hp : p ∈ Chord.small) :
    chargeAt x (left 𝓜 p (-12)) (join (left 𝓜 p (-12)) (𝓜 (observer p t)))
      (𝓜 (wall (Chord.cap p))) ≤ score x 𝓜 p t 1 p p := by
  have hm := m.planar
  have hf := family m hr hp
  have hZ : IsOpen (observer p t) := hf.open_reserve
  have hz : Apart (𝓜 (Chord.cap p 12)) (𝓜 (observer p t)) := hm.locality hf.reserve_disjoint

  have hd : Apart (left 𝓜 p (-12)) (𝓜 (wall (Chord.cap p))) :=
    hm.locality (Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (subset_closure h₁.1))
  rw [score,shown_full hp]
  exact Strong.Opening.endpoint hx (open_matrix hm (planeNet_openLimit _) hf.open_wall)
    (open_matrix hm (planeNet_openLimit _) hZ) hd le_rfl
    (join_le.mpr ⟨hm.isotone inter_subset_right,hm.isotone sdiff_subset⟩) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
