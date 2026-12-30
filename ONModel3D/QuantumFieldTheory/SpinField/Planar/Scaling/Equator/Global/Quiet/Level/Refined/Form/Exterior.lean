module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Decrease
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exterior mutual information can be corrected entirely by
interior relative entropies. For each finite inner matrix factor,
purity trades its exterior information for twice its entropy minus
its information with the relative commutant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Form

open Filter MeasureTheory Set
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Linear (cost Supported Recovers relative_spectral recovers)
open Corner.Mix (Admissible Together reading_tendsto reading_mono direction_support weight_direction)
open Read.Mix (direction norm_direction value gain)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N F P Q X Y : VonNeumannAlgebra H} {x y u v Ω : H}
    {S : ℕ → VonNeumannAlgebra H}

local notation "R" => Corner.Mix.reading

structure InteriorDomain (P Q : VonNeumannAlgebra H) (x Ω : H) : Prop where
  relative : Admissible Q x Ω
  measured : Measured P Q.commutant x

def exterior (P Q : VonNeumannAlgebra H) (x Ω : H) : ℝ :=
  value P Q.commutant x + R P x Ω + R Q x Ω - R (truncateRail Q P) x Ω

private theorem relative_join (hf : Factor F) (h : F ≤ Q) :
    join F (truncateRail Q F) = Q :=
  (join_comm ..).trans (hf.join_relative h)

private theorem exterior_eq (hf : Factor F) (h : F ≤ Q) (x Ω : H) :
    exterior F Q x Ω = 2*expectation F x Ω - joint F (truncateRail Q F) x Ω := by
  by_cases hx : x = 0
  · simp [hx,exterior,joint,expectation,Read.Mix.value_zero,Corner.Mix.reading_zero]
  have he := hf.purification (norm_direction hx) (show Apart Q.commutant F from anti h)
  rw [show cap Q.commutant F = truncateRail Q F from (truncateRail_eq Q F).symm] at he
  rw [exterior,joint,relative_join hf h,expectation,Read.Mix.value,Read.Mix.value]
  linarith only [congrArg (fun t => ‖x‖^2*t) he]

variable [TopologicalSpace.SeparableSpace H]

theorem exterior_factor (hf : Factor F) (h : F ≤ Q) (ht : Approximable (truncateRail Q F))
    (he : Together Q x y u v) (hΩ : ‖Ω‖ = 1)
    (hx : Admissible Q x Ω) (hy : Admissible Q y Ω)
    (hu : Admissible Q u Ω) (hv : Admissible Q v Ω) :
    exterior F Q x Ω + exterior F Q y Ω = exterior F Q u Ω + exterior F Q v Ω := by
  have hh := expectation_sum hf (he.mono h) (hx.support.mono h) (hy.support.mono h)
    (hu.support.mono h) (hv.support.mono h)
  have hl := (relative_join hf h).le
  have hd : Apart (truncateRail Q F) F := (le_meet.mp le_rfl).2
  have hk := joint_sum hf ht hd.symm (he.mono hl) hΩ (hx.mono hΩ hl) (hy.mono hΩ hl)
    (hu.mono hΩ hl) (hv.mono hΩ hl)
  simp only [exterior_eq hf h]
  linarith only [hh,hk]

theorem exterior_limit (hs : Matrices atTop S P) (h : P ≤ Q)
    (hΩ : ‖Ω‖ = 1) (hx : InteriorDomain P Q x Ω) :
    Tendsto (fun n => exterior (S n) Q x Ω) atTop (𝓝 (exterior P Q x Ω)) :=
  (((mutual_tendsto hs (show Apart Q.commutant P from anti h).symm hx.measured).add
    (reading_tendsto (hx.relative.mono hΩ h) hΩ (recovers hs _ _))).add_const _).sub
    (Dual.truncate_tendsto hs hΩ hx.relative)

theorem exterior_sum (hp : Approximable P) (hq : Approximable Q) (h : P ≤ Q)
    (hq' : Cyclic Q.commutant Ω) (ht : Cyclic (truncateRail Q P) Ω)
    (he : Together Q x y u v) (w : Vacuum Ω)
    (hx : InteriorDomain P Q x Ω) (hy : InteriorDomain P Q y Ω)
    (hu : InteriorDomain P Q u Ω) (hv : InteriorDomain P Q v Ω) :
    exterior P Q x Ω + exterior P Q y Ω = exterior P Q u Ω + exterior P Q v Ω := by
  obtain ⟨S,hs⟩ := hp
  have hl {z : H} (hz : InteriorDomain P Q z Ω) := exterior_limit hs h w.unit hz
  refine tendsto_nhds_unique_of_eventuallyEq ((hl hx).add (hl hy)) ((hl hu).add (hl hv)) ?_
  refine .of_forall fun n => ?_
  have hm : truncateRail Q P ≤ truncateRail Q (S n) :=
    le_meet.mpr ⟨truncateRail_le ..,((le_meet.mp (le_refl (truncateRail Q P))).2.trans
      (anti (hs.subset n)))⟩
  have hS := (hs.subset n).trans h
  have ha := w.truncate_approximable hq (hs.factor n).approximable hS hq' (ht.mono hm)
  exact exterior_factor (hs.factor n) hS ha he w.unit hx.relative hy.relative hu.relative hv.relative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Form
