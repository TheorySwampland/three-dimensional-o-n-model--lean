module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Actor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Form
import Mathlib.Tactic.Ring

/-! The three fixed terms and the empty cell transform together with the two sides of the annular edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Cut (outer)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {v Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
local notation "W" => placed (planeNet G.net) s

variable {P Q R : VonNeumannAlgebra H}

theorem exterior (h : U Ω = Ω) (hv : ‖v‖ = 1) (P Q : VonNeumannAlgebra H) :
    Form.exterior (conjugate U P) (conjugate U Q) (U v) Ω = Form.exterior P Q v Ω := by
  have he : truncateRail (conjugate U Q) (conjugate U P) = conjugate U (truncateRail Q P) := by
    rw [truncateRail_eq,truncateRail_eq,← conjugate_commutant,conjugate_join,← conjugate_commutant]
  rw [Form.exterior,Form.exterior,Read.Mix.value_unit ((U.norm_map _).trans hv),
    Read.Mix.value_unit hv,he,reading U hv h,reading U hv h,reading U hv h,
    conjugate_commutant,mutualInfo_conjugate U hv]

theorem fixed (h : U Ω = Ω) (hv : ‖v‖ = 1) (hΩ : ‖Ω‖ = 1)
    (hm : conjugate U (M ∅) = M ∅) :
    Window.head (conjugate U P) (conjugate U Q) (conjugate U R) M (U v) Ω =
      Window.head P Q R M v Ω := by
  have hs (B D : VonNeumannAlgebra H) :
      mutualInfo Ω (conjugate U B) (conjugate U D) = mutualInfo Ω B D := by
    simpa only [h] using mutualInfo_conjugate U hΩ B D
  have hh := reading U hv h (M ∅)
  rw [hm] at hh
  simp only [Window.head,Local.rail,exterior h hv,U.norm_map,hh,Belt.gaps,
    conjugate_commutant,hs]

theorem head (h : Actor (planeNet G.net) G.vacuum U (s • c) (s*b))
    (m : Seamless (planeNet G.net)) (hc : Corner.Circles G) (hs : 0 < s)
    (hn : Narrow b i o) (hv : ‖v‖ = 1) (hΩ : ‖G.vacuum‖ = 1) :
    Window.rear W (U v) G.vacuum c b i o = Window.front W v G.vacuum c b i o := by
  have he : conjugate U (W ∅) = W ∅ := by
    simpa only [image_empty] using (actor hs h).2 ∅ isOpen_empty (notMem_empty c)
  rw [Window.rear,Window.front,
    ← disks h m hc hs hn.inside hn.outside hn.product,
    ← disks h m hc hs hn.positive hn.positive (sq b).symm,
    ← disks h m hc hs hn.outside hn.inside ((mul_comm ..).trans hn.product)]
  exact fixed h.1 hv hΩ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
