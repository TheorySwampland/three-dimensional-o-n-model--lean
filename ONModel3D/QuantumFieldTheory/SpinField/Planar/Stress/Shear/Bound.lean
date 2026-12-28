module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Scalar

/-! A finite upper bound and a canonical limit for the normalized
four-spin shear from the magnetic assumptions alone. In addition,
the angular deficit vanishes along positive widths tending to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Shear

open Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Angle (Regular Isotropic Antipodal)
open Insertion

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ}

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

def coordinate (i : Fin 3) : Direction := ⟨Angle.e i, Angle.radius_e i⟩

theorem shellState_chord (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
      Function.Injective x → G 4 (.inl ∘ l) x = K 4 l x)
    (hr : 0 < r) (hr' : r < 1) (u v : Direction) :
    chordSquare K r u.val v.val =
      ‖shellState G Δ r v.val - shellState G Δ r u.val‖ ^ 2 := by
  rw [chordSquare, ← shellState_inner hc hm hr hr' u u,
    ← shellState_inner hc hm hr hr' v v, ← shellState_inner hc hm hr hr' v u,
    ← shellState_inner hc hm hr hr' u v, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm (shellState G Δ r u.val)]
  ring

theorem chord_mass (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
      Function.Injective x → G 4 (.inl ∘ l) x = K 4 l x)
    (hr : 0 < r) (hr' : r < 1) :
    chordSquare K r (coordinate 0).val (coordinate 1).val ≤ angularMass G Δ r := by
  rw [shellState_chord hc hm hr hr']
  have ht := Angle.chord_first (shellState_regular hc hr hr') (shellState_isotropic hc hr hr')
    (shellState_antipodal hc hr hr') (Angle.pair_e (by decide : (0 : Fin 3) ≠ 1))
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (Angle.mass_first _)

theorem chord_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ B : ℝ, ∀ r, 0 < r → r ≤ 1 / 4 →
      chordSquare K r (coordinate 0).val (coordinate 1).val / r ^ 6 ≤ B := by
  have hc := magneticExtension_conformal hν hS hs
  have hm (l : Fin 4 → Fin 2) (x : Config 2 4) (_ : Function.Injective x) :
      magneticExtension K 4 (.inl ∘ l) x = K 4 l x :=
    congrFun (magneticExtension_spin K 4 l) x
  obtain ⟨B, hb⟩ := energy_bound (radial_energy hν hS hs hc hm)
  refine ⟨B, fun t ht ht' => le_trans ?_ (hb t ht ht')⟩
  exact div_le_div_of_nonneg_right (chord_mass hc hm ht (by linarith)) (by positivity)

theorem square_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ B : ℝ, ∀ r, 0 < r → r ≤ 1 / 4 → 0 ≤ shearSquare (K 4) Δ r ∧
      shearSquare (K 4) Δ r ≤ B := by
  have hc := magneticExtension_conformal hν hS hs
  have hm (l : Fin 4 → Fin 2) (x : Config 2 4) (_ : Function.Injective x) :
      magneticExtension K 4 (.inl ∘ l) x = K 4 l x :=
    congrFun (magneticExtension_spin K 4 l) x
  obtain ⟨B, hb⟩ := chord_bound hν hS hs
  refine ⟨chordScale Δ * B, fun t ht ht' => ⟨square_nonneg hc hm ht (by linarith), ?_⟩⟩
  have he : (coordinate 0).val ⬝ᵥ (coordinate 1).val = 0 :=
    (Angle.pair_e (by decide : (0 : Fin 3) ≠ 1)).perp
  rw [chord_square hc hm ht (by linarith) _ _ he]
  exact mul_le_mul_of_nonneg_left (hb t ht ht') (chordScale_pos Δ).le

theorem square_subpower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ) :
    Subpower (shearSquare (K 4) Δ) := by
  obtain ⟨B, hb⟩ := square_bound hν hS hs
  apply Subpower.of_bound (C := B)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with t ht ht'
  rw [Real.norm_eq_abs, abs_of_nonneg (hb t ht ht'.le).1]
  exact (hb t ht ht'.le).2

theorem square_monotone (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ) :
    MonotoneOn (shearSquare (K 4) Δ) (Set.Ioo 0 1) :=
  monotone_square (by linarith [hs.lower]) (magneticExtension_conformal hν hS hs)
    (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) (square_subpower hν hS hs)

theorem square_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ) :
    Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 (sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1))) :=
  limit_square (by linarith [hs.lower]) (magneticExtension_conformal hν hS hs)
    (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) (square_subpower hν hS hs)

theorem deficit_seq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝[>] 0) ∧
      Tendsto (fun n => Angle.deficit (shellState (magneticExtension K) Δ (R n)) / (R n) ^ 6)
        atTop (𝓝 0) := by
  have hc := magneticExtension_conformal hν hS hs
  obtain ⟨R, hR, h⟩ := energy_deficit (radial_energy hν hS hs hc
    (fun l x _ => congrFun (magneticExtension_spin K 4 l) x))
  refine ⟨R, hR, ?_⟩
  have he := h.const_mul (9 / 8)
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  ring

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
