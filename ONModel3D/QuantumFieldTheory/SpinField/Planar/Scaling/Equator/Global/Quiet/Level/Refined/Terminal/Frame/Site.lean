module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Turn.Result
import Mathlib.Tactic.Linarith

/-! Pay all three physical increments at the same frame in either orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Remote

open Set Metric Filter Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Cell (Seam rim_inter)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x : H}
    {D E F L U W K V : Set ℂ} {Y : VonNeumannAlgebra H} {q : ℝ}
    {f k : Frame} {C A a b h h₀ r s t l T u v : ℝ} {p : ℂ}

local notation "𝓜" => planeNet G.net

variable {e : Bool} {d : ℝ}

theorem site (s₀ : Wing.Setting G ξ T C) (ht : Tariff G ξ T C)
    (hx : Shoulder A h₀ l a b p (face e F E) (face e E F) f k)
    (hc : 0 ≤ A*h₀) (hd : A*h₀ ≤ h/10^10) (hs : A^4*h₀^2 ≤ h^2/10^16)
    (ha : |a| ∈ Icc (1/2:ℝ) 10) (hb : |b| ∈ Icc (1/2:ℝ) 10)
    (hL : d ∈ Ioc (0:ℝ) (1/10^80)) (hh : h ∈ Icc (d^2) (d/10^10)) (hl : 2*d ≤ l)
    (hr : t ∈ Icc (10^16*d) Pivot.Tent.arm) (hu : 0 ≤ u)
    (hp : Toll (ξ T) 𝓜 a b d t u u)
    (hw : IsOpen W) (hF : IsOpen F) (hE : IsOpen E)
    (ha' : Seam 𝓜 (frontier W)) (hu' : Seam 𝓜 (frontier F)) (hv : Seam 𝓜 (frontier E))
    (hi : F ⊆ E) (hg : E ⊆ V) (hs' : f.disk (2*d) ⊆ W) (ht' : W ⊆ V)
    (hm : closure (E \ F) ⊆ f.disk (2*d)) :
    Fees 𝓜 (ξ T) V W F E (price h d C u u) := by
  have hb' := (sq_pos_of_pos hL.1).trans_le hh.1
  have hh' : 2*d ≤ 1/100 := by linarith only [hL.2]
  have hi' := face_mono e hi
  have hD (q : Bool) := Turn.bound s₀ ht hx.visible hx.supports
    (by linarith only [hd,hb'] : A*h₀ ≤ h/10^8) ha hb hL hh hr hu hu hp
    (hx.facing ha.2 hb.2 hc hd hs hb' hh' hl hi' q)
  obtain ⟨_,_,⟨q⟩⟩ := s₀.source
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  refine fees m s₀.circles q.unit s₀.vacuum (f.disk_open _) (f.disk_bounded
    (by linarith only [hx.visible] : -(3/4:ℝ) ≤ f.base 0) hh')
    (f.disk_rim m s₀.rotations _) hw hF hE ha' hu' hv hi hg hs' ht' hm ?_ ?_
  · have hp := hD e
    cases e <;> simp [face,hF.interior_eq,hE.interior_eq] at hp <;> exact hp
  cases e
  · simpa only [face,ite_true,Bool.false_eq_true,ite_false,interior_compl,Set.sdiff_eq] using hD true
  simpa only [face,ite_true,Bool.false_eq_true,ite_false,interior_compl,Set.sdiff_eq] using hD false

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Remote
end
