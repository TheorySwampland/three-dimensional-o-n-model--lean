module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Reflect
public import UniqueCFT.Entropy.Pulse.Increment
import Mathlib.Tactic.Linarith

/-! Exchange the order of two measured additions. Where the last
addition has finite ordinary information the corresponding term can
be subtracted as a real difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {x Ω : H} {P Q X Y B N : VonNeumannAlgebra H}

omit [TopologicalSpace.SeparableSpace H] in
theorem difference (hx : ‖x‖ = 1) (a : Form.Triple P Y X)
    (hf : FiniteInfo x Y (join P X)) :
    delta x P X Y ≠ ⊤ ∧
    (delta x P X Y).toReal = mutualInfo x Y (join P X) - mutualInfo x Y P := by
  rw [delta,a.base.symmetry hx a.left a.right a.px a.py a.xy,
    hf.charge_eq hx a.base a.left a.right a.py (a.px.join_left a.xy.symm),change]
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal
    (sub_nonneg.mpr (hf.mutual_mono hx (le_join_left ..)))⟩

theorem exchange (hx : ‖x‖ = 1) (a : Form.Triple P Y X)
    (b : Form.Triple P B X) (h : Apart Y B) :
    delta x P X Y + delta x (join P Y) X B =
      delta x P X B + delta x (join P B) X Y := by
  have hp := a.base.arm_split hx a.right a.left b.left a.py a.px b.px a.xy.symm b.xy.symm h
  have hq := b.base.arm_split hx b.right b.left a.left b.py b.px a.px b.xy.symm a.xy.symm h.symm
  have : Nontrivial H := ⟨x,0,fun he => by simp [he] at hx⟩
  have ht := a.base.join_of_apart a.left a.px
  have hu := b.base.join_of_apart b.left b.px
  rw [a.base.symmetry hx a.right a.left a.py a.px a.xy.symm,
    ht.symmetry hx a.right b.left a.apart (b.px.join_left h) b.xy.symm] at hp
  rw [join_comm B Y,b.base.symmetry hx b.right b.left b.py b.px b.xy.symm,
    hu.symmetry hx b.right a.left b.apart (a.px.join_left h.symm) a.xy.symm] at hq
  exact hp.symm.trans hq

theorem swap_increment (hx : ‖x‖ = 1) (a : Form.Triple P Y X)
    (b : Form.Triple P B X) (h : Apart Y B)
    (hf : FiniteInfo x B (join (join P Y) X)) (hd : delta x P X Y ≠ ⊤) :
    (delta x P X Y).toReal - (delta x (join P B) X Y).toReal =
      mutualInfo x B (join P X) + mutualInfo x B (join P Y) -
        mutualInfo x B P - mutualInfo x B (join (join P Y) X) := by
  have : Nontrivial H := ⟨x,0,fun he => by simp [he] at hx⟩
  obtain ⟨hl,he⟩ := difference hx b (hf.mono hx le_rfl (join_mono (le_join_left ..) le_rfl))
  obtain ⟨hr,hg⟩ := difference hx
    (show Form.Triple (join P Y) B X from ⟨a.base.join_of_apart a.left a.px,b.left,a.right,
      b.px.join_left h,a.apart,b.xy⟩) hf
  have hu := exchange hx a b h
  have hv : delta x (join P B) X Y ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (hu ▸ ENNReal.add_ne_top.mpr ⟨hd,hr⟩ :
      delta x P X B + delta x (join P B) X Y ≠ ⊤)).2
  have hw := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_add hd hr,ENNReal.toReal_add hl hv] at hw
  linarith only [hw,he,hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity
