module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Point

/-! Average the two pointwise estimates and apply the disjoint-path estimate inside the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

variable {r : Region} {δ : ℝ} {l : Schedule}

theorem continuous_jointWeight {Ω : Finset Site} (ω : BondState Ω) :
    Continuous (fun w : Pattern 2 Ω => jointWeight w ω) := by
  refine Continuous.mul (continuous_finsetProd _ fun e _ => ?_) continuous_const
  refine (continuous_edge (flat ω e)).comp ?_
  exact (continuous_const.mul (((EuclideanSpace.proj e.1).continuous.comp
    (continuous_apply (Angle.start Ω e.2)).subtypeVal).abs)).mul
      (((EuclideanSpace.proj e.1).continuous.comp
        (continuous_apply (Angle.stop Ω e.2)).subtypeVal).abs)

variable (τ : BondState (D r)) (u : Pattern 2 (D r))

theorem continuous_stage (E : Finset (Table r)) : Continuous (stage τ E) :=
  continuous_finsetSum _ fun _ _ => continuous_jointWeight _

theorem continuous_point (p : Requests (A r)) : Continuous (point τ u p) :=
  ((inner (restrict τ)).continuous_partition p).comp
    (((inner (restrict τ)).continuous_rates _).comp
      (continuous_pi fun x => continuous_angle _ _ x))

theorem point_integral (p : Requests (A r)) :
    (∫ v, point τ u p v ∂reference 2 (A r)) =
      Path.sum (model (restrict τ) u) (fun _ => 1) p := by
  simp only [Path.sum, avg, one_mul, graph_model]
  rfl

def mean (E : Finset (Table r)) : ℝ :=
  ∫ v : Pattern 2 (A r), stage τ E (refill (interior r) u v) ∂reference 2 (A r)

theorem mean_lower :
    fixedMass τ u * Path.sum (model (restrict τ) u) (fun _ => 1) [] ≤
      mean τ u (trials r) * factor r := by
  rw [← point_integral, mean, ← integral_const_mul, ← integral_mul_const]
  exact integral_mono
    ((continuous_const.mul (continuous_point τ u [])).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    ((((continuous_stage τ (trials r)).comp (continuous_refill (interior r) u)).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
    (point_lower τ u)

theorem mean_upper {p : Requests (A r)}
    (hp : ∀ b, Central b → Links (localState τ b) l → (inner (restrict τ)).Pairs b p) :
    mean τ u (success τ l) * factor r ≤
      2 ^ count r.s r.L (recState τ) * fixedMass τ u *
        Path.sum (model (restrict τ) u) (fun _ => 1) p := by
  rw [← point_integral, mean, ← integral_const_mul, ← integral_mul_const]
  exact integral_mono
    ((((continuous_stage τ (success τ l)).comp (continuous_refill (interior r) u)).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul (continuous_point τ u p)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (fun v => point_upper τ u v hp)

theorem mean_bound (h : OnePair (A r) (S r) (T r) δ) (hδ : 0 ≤ δ)
    (hl : ∀ a ∈ l, a.2.1 ∈ cubeWall r.s ∧ a.2.2 ∈ cubeWall r.L) :
    mean τ u (success τ l) ≤
      2 ^ count r.s r.L (recState τ) * δ ^ l.length * mean τ u (trials r) := by
  obtain ⟨p,hlen,ha,hb⟩ := requests τ hl
  have hp := path_bound h (disjoint r) hδ (model (restrict τ) u) p ha _ (legal_one _ _ _)
  rw [hlen] at hp
  apply le_of_mul_le_mul_right _ (factor_pos r)
  refine (mean_upper τ u hb).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) (fixedMass_nonneg τ u))).trans ?_
  rw [mul_assoc (_ * δ ^ l.length)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mean_lower τ u) (by positivity))
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
