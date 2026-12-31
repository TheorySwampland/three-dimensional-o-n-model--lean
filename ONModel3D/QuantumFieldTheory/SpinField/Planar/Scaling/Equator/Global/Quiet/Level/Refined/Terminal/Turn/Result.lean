module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Turn.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Fee
import Mathlib.Tactic.Linarith

/-! A centered tariff applies at any visible common endpoint.
Both observation sets and the entire commutant of their frame
are transported by the same physical rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Turn

open Real Set Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (conjugate conjugate_commutant)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T C : ℝ}

local notation "𝓜" => planeNet G.net

theorem bound (s : Wing.Setting G ξ T C) (ht : Tariff G ξ T C)
    {f k : Frame} {a b h L t u v A h₀ : ℝ} (hf : -(2/3:ℝ) ≤ f.base 0)
    (hk : Bend f k a b A h₀) (hc : A*h₀ ≤ h/10^8)
    (ha : |a| ∈ Icc (1/2:ℝ) 10) (hb : |b| ∈ Icc (1/2:ℝ) 10)
    (hL : L ∈ Ioc (0:ℝ) (1/10^80)) (hh : h ∈ Icc (L^2) (L/10^10))
    (hr : t ∈ Icc (10^16*L) Pivot.Tent.arm) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : Toll (ξ T) 𝓜 a b L t u v) {e : Bool} {N U : Set ℂ}
    (hd : Facing f k a b h L e N U) :
    chargeAt (ξ T) (𝓜 N) (𝓜 U) (𝓜 (f.disk (2*L))).commutant ≤
      ENNReal.ofReal (price h L C u v) := by
  let j := Frame.origin f.hand f.hh
  obtain ⟨m⟩ := Frame.move s.rotations (by linarith only [hf] : -(3/4:ℝ) ≤ f.base 0)
    (show -(3/4:ℝ) ≤ j.base 0 by change -(3/4:ℝ) ≤ 1; norm_num) rfl
  have hw : 2*L ≤ 1/100 := by linarith only [hL.2]
  have hi (g : Frame) : g.disk (2*L) ⊆ g.disk (1/100) := fun _ hz => lt_of_lt_of_le hz hw
  have he := m.region (f.disk_open _) (hi f) (hi j) fun z hz => by
    simp only [Frame.disk,mem_ofPred_eq,m.distance hz]
  have hU := hd.inside.trans (hi f)
  rw [← chargeAt_conjugate m.unitary s.vacuum.unit,← conjugate_commutant,m.source,
    m.image hd.lower (hd.nested.trans hU),m.image hd.upper hU,he]
  obtain ⟨g,hg⟩ := data hk hc ha hb hL hh f.hand f.hh
  exact ht g hg hr hu hv hp (image m hk.1 hw hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Turn
end
