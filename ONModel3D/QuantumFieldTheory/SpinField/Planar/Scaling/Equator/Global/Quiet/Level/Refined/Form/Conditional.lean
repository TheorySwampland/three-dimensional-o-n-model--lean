module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Adjoin
public import UniqueCFT.Entropy.WordArm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Estimate

/-! The four relative entropies remove the nonlinear part of a
conditional information reading. The resulting form is local to
the joined algebra and respects arbitrary two-term decompositions
of a state, also for vectors of unequal or zero norm. -/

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

/-- The open common part P and the two disjoint additions X and Y. -/
structure Triple (P X Y : VonNeumannAlgebra H) : Prop where
  base : Approximable P
  left : Approximable X
  right : Approximable Y
  px : Apart P X
  py : Apart P Y
  xy : Apart X Y

structure Domain (P X Y : VonNeumannAlgebra H) (x Ω : H) : Prop where
  relative : Admissible (join (join P X) Y) x Ω
  charge : x ≠ 0 → chargeAt (direction x) P (join P X) Y ≠ ⊤

def information (P X Y : VonNeumannAlgebra H) (x : H) : ℝ :=
  ‖x‖^2 * (chargeAt (direction x) P (join P X) Y).toReal

def conditional (P X Y : VonNeumannAlgebra H) (x Ω : H) : ℝ :=
  information P X Y x + R (join P X) x Ω + R (join P Y) x Ω -
    R P x Ω - R (join (join P X) Y) x Ω

theorem Triple.apart (a : Triple P X Y) : Apart (join P X) Y :=
  a.py.join_left a.xy

theorem Triple.tendsto_gain (a : Triple P X Y) (h : Matrices atTop S Y)
    (hx : Domain P X Y x Ω) :
    Tendsto (fun n => gain (S n) P (join P X) x) atTop (𝓝 (information P X Y x)) := by
  by_cases hz : x = 0
  · simp only [hz,information,norm_zero,zero_pow two_ne_zero,zero_mul,Read.Mix.gain_zero]
    exact tendsto_const_nhds
  have hn := norm_direction hz
  have hu := a.base.arm_tendsto hn a.left h a.px a.py a.xy
  have ht := (ENNReal.tendsto_toReal (hx.charge hz)).comp hu
  refine (ht.const_mul (‖x‖^2)).congr fun n => ?_
  have hm := (h.factor n).mutual_mono hn (le_join_left P X)
    (a.apart.symm.mono (h.subset n) le_rfl)
  rw [Function.comp_apply,change,ENNReal.toReal_ofReal (sub_nonneg.mpr hm),Read.Mix.gain,
    Read.Mix.value,Read.Mix.value,mul_sub]

variable [TopologicalSpace.SeparableSpace H]

theorem Triple.tendsto_test (a : Triple P X Y) (h : Matrices atTop S Y)
    (hΩ : ‖Ω‖ = 1) (hx : Domain P X Y x Ω) :
    Tendsto (fun n => test (S n) P (join P X) x Ω) atTop (𝓝 (conditional P X Y x Ω)) := by
  have hl := join_mono (le_join_left P X) (le_refl Y)
  have ht := reading_tendsto (hx.relative.mono hΩ hl) hΩ (recover_join h P _ _)
  have hu := reading_tendsto hx.relative hΩ (recover_join h (join P X) _ _)
  exact ((((a.tendsto_gain h hx).add_const _).add ht).sub_const _).sub hu

theorem Triple.sum (a : Triple P X Y) (he : Together (join (join P X) Y) x y u v)
    (hΩ : ‖Ω‖ = 1) (hx : Domain P X Y x Ω) (hy : Domain P X Y y Ω)
    (hu : Domain P X Y u Ω) (hv : Domain P X Y v Ω) :
    conditional P X Y x Ω + conditional P X Y y Ω =
      conditional P X Y u Ω + conditional P X Y v Ω := by
  have : Nontrivial H := ⟨Ω,0,fun h => by simp [h] at hΩ⟩
  obtain ⟨S,h⟩ := a.right
  have ht {z : H} (hz : Domain P X Y z Ω) := a.tendsto_test h hΩ hz
  refine tendsto_nhds_unique_of_eventuallyEq ((ht hx).add (ht hy)) ((ht hu).add (ht hv)) ?_
  refine .of_forall fun n => ?_
  have hl := join_mono (le_refl (join P X)) (h.subset n)
  exact test_sum (h.factor n) a.base (a.base.join_of_apart a.left a.px) (le_join_left ..)
    (a.apart.mono le_rfl (h.subset n)) (he.mono hl) hΩ (hx.relative.mono hΩ hl)
    (hy.relative.mono hΩ hl) (hu.relative.mono hΩ hl) (hv.relative.mono hΩ hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Form
