module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Adjoin
public import UniqueCFT.Entropy.WordPurifies
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The corrected ordinary mutual information of two separated
windows, now with both algebras allowed to be infinite. Finiteness
of the real mutual information means integrability of its score. -/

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

open UniqueCFT.Entropy.Kosaki (integrand)

def Measured (P Q : VonNeumannAlgebra H) (x : H) : Prop :=
  x ≠ 0 → IntegrableOn (integrand (resolvent (direction x) P Q)) (Ioi 0)

theorem mutual_tendsto (hs : Matrices atTop S P) (h : Apart P Q)
    (hx : Measured P Q x) :
    Tendsto (fun n => value (S n) Q x) atTop (𝓝 (value P Q x)) := by
  by_cases hz : x = 0
  · simp only [hz,Read.Mix.value_zero]
    exact tendsto_const_nhds
  have hu := norm_direction hz
  unfold Read.Mix.value
  refine Tendsto.const_mul _ ?_
  apply tendsto_integral_of_dominated_convergence
    (F := fun n => integrand (resolvent (direction x) (S n) Q))
    (f := integrand (resolvent (direction x) P Q))
    (integrand (resolvent (direction x) P Q)) _ (hx hz)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (integrand_nonneg hu _ _ ht)]
    exact sub_le_sub_right (resolvent_mono hu (hs.subset n) le_rfl ht) _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh := (hs.inner (direction x)).resolvent_tendsto hu Q ht
    rw [resolvent_swap hu h.symm ht] at hh
    exact (hh.congr (fun n => resolvent_swap hu (h.symm.mono le_rfl (hs.subset n)) ht)).sub_const _
  · exact fun n => ((hs.factor n).integrable hu (h.mono (hs.subset n) le_rfl)).aestronglyMeasurable

structure Pair (P Q : VonNeumannAlgebra H) (x Ω : H) : Prop where
  relative : Admissible (join P Q) x Ω
  measured : Measured P Q x

variable [TopologicalSpace.SeparableSpace H]

theorem pair_limit (hs : Matrices atTop S P) (h : Apart P Q)
    (hΩ : ‖Ω‖ = 1) (hx : Pair P Q x Ω) :
    Tendsto (fun n => joint (S n) Q x Ω) atTop (𝓝 (joint P Q x Ω)) := by
  have he : Recovers (fun n => join (S n) Q) (join P Q) (direction x) Ω := by
    simp only [join_comm _ Q]
    exact recover_join hs Q _ _
  exact (((mutual_tendsto hs h hx.measured).add
    (reading_tendsto (hx.relative.mono hΩ (le_join_left ..)) hΩ (recovers hs _ _))).add_const _).sub
    (reading_tendsto hx.relative hΩ he)

theorem pair_sum (hp : Approximable P) (hq : Approximable Q) (hd : Apart P Q)
    (he : Together (join P Q) x y u v) (hΩ : ‖Ω‖ = 1)
    (hx : Pair P Q x Ω) (hy : Pair P Q y Ω) (hu : Pair P Q u Ω) (hv : Pair P Q v Ω) :
    joint P Q x Ω + joint P Q y Ω = joint P Q u Ω + joint P Q v Ω := by
  obtain ⟨S,hs⟩ := hp
  have ht {z : H} (hz : Pair P Q z Ω) := pair_limit hs hd hΩ hz
  refine tendsto_nhds_unique_of_eventuallyEq ((ht hx).add (ht hy)) ((ht hu).add (ht hv)) ?_
  refine .of_forall fun n => ?_
  have hl := join_mono (hs.subset n) (le_refl Q)
  exact joint_sum (hs.factor n) hq (hd.mono (hs.subset n) le_rfl) (he.mono hl) hΩ
    (hx.relative.mono hΩ hl) (hy.relative.mono hΩ hl) (hu.relative.mono hΩ hl) (hv.relative.mono hΩ hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Form
