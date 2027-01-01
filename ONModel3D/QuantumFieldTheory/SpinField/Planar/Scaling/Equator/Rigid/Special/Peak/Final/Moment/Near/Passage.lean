module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Cost.Statement
import Mathlib.Tactic.Linarith

/-! Use the near exchange estimate with the actual smaller aperture in moving units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Insertion (coefficient)

namespace Near

variable {F : Frame} {w : Window} {B H G K r d l M a q p C L u v : ℝ}
    {g : Primitive.Control} {S : Shell F.ν B g} {f ω : Point 2 → ℝ}
    {W X J : Site → ℝ} {i : Fin 3} {n : ℕ} {c : Point 2}

theorem raise (h : F.PairWindow S M a q l C p L) (hv : l ≤ v) (hs : 8*v ≤ 1) :
    F.PairWindow S M a q v C p L := by
  have hδ : 0 ≤ Shell.δ := by unfold Shell.δ; norm_num
  exact ⟨h.ready.extend hv hs,fun b hb => h.chain b ⟨hv.trans hb.1,hb.2⟩,
    h.slow,h.time,h.signal,h.inner.trans hv,h.smooth.trans (pow_le_pow_left₀ h.ready.positive.le hv 2),
    h.large.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hδ) (exp_pos _).le),
    h.start.trans (Frame.inner_mono F.t hv),h.scalar,h.initial.trans hv,h.count⟩

theorem passage {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (C : ℝ) :
    ∃ K > (0:ℝ), ∀ {F : Frame} (he : F.ν = ν) {w M a q p l}, Packet F (he.symm ▸ S) w M a q p C l →
      8*w.v ≤ 1 → F.NearExchange (he.symm ▸ S) M a w.v K p := by
  obtain ⟨K,hK,h⟩ := S.exchange C
  refine ⟨K,hK,?_⟩
  intro F he w M a q p l hp hv
  subst ν
  change Packet F S w M a q p C l at hp
  obtain ⟨L,hw,Y,O,T,ht,h₁,h₂⟩ := hp.common
  exact h rfl (raise hw hp.aperture hv) ht h₁ (fun t hy =>
    h₂ t ⟨hy.1,hy.2.trans (le_add_of_nonneg_right (mul_nonneg g.rate.le hp.depth))⟩)

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
