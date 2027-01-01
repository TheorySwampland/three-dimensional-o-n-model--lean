module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Reserve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Realize the prescribed endpoint allowance on the long-period lattice. Choose the same aligned unit small enough for a second protection radius fixed before the long period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical NonGaussian Filter MeasureTheory
open Eliminate (Label low realize averaged)
open Equator.Rigid (normalizedKernel Measured)
open Letter.Packet.Field.Annulus.Symmetry (fixed sector fixedEigen)
open Mobius.Table (Outside)
open Mobius.Table.Power.Annular (kit)
open Coordinate (synth read dual)
open ContinuousLinearMap (adjoint)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (realize_frames)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height (Lift control)

variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}

variable (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v C : ℝ} {m : ℕ}

local notation "c" => averaged s.system s.orthogonal e c₀
local notation "d" => averaged s.system s.orthogonal e d₀
local notation "B" => (β:ℝ)^j

theorem aligned_cost {U : ℝ} (hA : 4096 ≤ A) (hB : A^2 < B)
    (hU : A ≤ U) (hU' : U^2 < B)
    (hβ : 1 < (β:ℝ)) (hj : j ≠ 0) (hC : 0 < C) (hb : b ≤ Mobius.Table.unit/2)
    (hP : 0 ≤ P) (hs : 36*B^3 ≤ B^P)
    (hc : Lift e s c 1) (hd : Lift e s d (min (1/8) (B^P)⁻¹))
    (hm : 20 ≤ m) (hp : 1 ≤ v) (hv : v * (B⁻¹)^m ≤ markPrice B)
    (hw : Budget (normalizedKernel Q) Δ (kit e c d) A B C m) :
    ∃ p : Template s e u y a b A β j c₀ d₀ v, p.frame.cost = C ∧
      Fit {p.frame with protect := U} ∧ Room.Margins {p.frame with protect := U} p.tuning ∧ p.spacious ∧
      ∃ k, p.frame.ends.unit.val = (Slot.scale p.frame k).val := by
  have hg : 4 * Real.exp 1 ≤ B := by
    have h₁ := pow_le_pow_left₀ (by norm_num) hA 2
    linarith only [Real.exp_one_lt_three,h₁,hB]
  have hl := one_lt_pow₀ hβ hj
  let z := configure Δ A c d hβ hj hC
  have hi : Tendsto (fun k : ℕ => j*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hj)) tendsto_id
  let z₁ := configure Δ U c d hβ hj hC
  obtain ⟨k,h,h₁⟩ := (hi.eventually ((realize_frames e c d hb s hA hB hg hβ hj hC).and
    (z₁.fit_annular hb (hA.trans hU) hU' hg))).exists
  let l := j*k
  obtain ⟨N,hn,ht,hmargin,hs'⟩ :=
    Room.prepare_strong (z.frame l 0 le_rfl) hA hU
  obtain ⟨K,⟨hK,hR⟩,hM⟩ := ((h N ht).and hs').exists
  let F := z.frame l K hK
  have hm' := control s.system e hP hl (pow_pos (one_pos.trans hl) 3).le hs
    hc.project hc.near hd.near
  have hL := Fixed.slice s e u hl hc.equivariant hd.equivariant
  obtain ⟨X⟩ := calibrate s e u y hR (hw.base hC hl hm) hn hm' hL
  have hpaid := Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.pay X.valid.sound
    hC (zero_lt_one.trans_le hp) hv hw
  obtain ⟨t,hp'⟩ := initial (F := F) X.valid.sound hp hpaid X.bound
  refine ⟨⟨F,N,rfl,rfl,rfl,hb,?_,hn,rfl,hc,hd,hpaid,X,t,hp'⟩,rfl,h₁ K hK,
    hmargin.transfer (G := {F with protect := U}) rfl rfl rfl N.normal N.vacuum,hM,k,rfl⟩
  exact fun q hq => Slot.placement z hb X.valid.fit hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
