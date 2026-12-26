module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Pole

/-! Uniform upper bound on every horizontal window at the chosen even time lag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

open PhaseDiagram
open FixedCenter.Large (prismMap)
variable {ν : ProbabilityMeasure (SpinConfiguration N)}

open Stiffness (HasSymbol HasSpinAmplitude IsPhase IsScaleRegular spinKernel zone momentumSq)
open Stiffness.Ward (Reads)

variable {K : Site → ℝ} {F : Stiffness.Momentum → ℂ}

theorem packet_bound (hK : ∀ x, K (-x) = K x) (hF : HasSymbol K 0 F) (hm : 0 < m)
    (hM : 0 < M) {B D : ℝ}
    (h : ∀ k ∈ zone, wave (test m) (k 0) * (F k).re ≤ slow m (k 0) * B + D) :
    packet K M (test m) ≤ B + D := by
  have hi : IntegrableOn (fun k => sheet M k * slow m (k 0) * B) zone :=
    (((continuous_sheet M).mul ((continuous_slow m).comp (continuous_apply 0))).mul
      continuous_const).integrableOn_Icc
  have hj : IntegrableOn (fun k => sheet M k * D) zone :=
    ((continuous_sheet M).mul continuous_const).integrableOn_Icc
  have hu : IntegrableOn (fun k => sheet M k * slow m (k 0) * B + sheet M k * D) zone :=
    hi.add hj
  have he := setIntegral_mono_on (integrable_packet hK hF (test m) M) hu measurableSet_Icc
    (fun k hk => by
      rw [mul_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left (h k hk) (sheet_nonneg _ _))
  rw [integral_add hi hj,integral_mul_const,integral_mul_const,integral_sheet_slow M hm,
    integral_sheet,← mul_add,packet_integral hK hF _ M hM] at he
  exact le_of_mul_le_mul_left he (size_pos hM)

theorem choose_test (hA : 0 ≤ A) (hK : ∀ x, K (-x) = K x)
    (hF : HasSymbol K 0 F) (hr : IsScaleRegular 1 F)
    (hp : Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 (A : ℂ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧ ∀ M : ℕ, 0 < M → packet K M (test m) ≤ A + ε := by
  obtain ⟨C,hC,h⟩ := pole_bound hA hr hp (half_pos hε)
  obtain ⟨l,hl⟩ := exists_nat_gt (8*C/ε)
  have hl' : 0 < l := Nat.cast_pos.mp ((by positivity : 0 ≤ 8*C/ε).trans_lt hl)
  have hu : 8/((2*l : ℕ):ℝ)*C ≤ ε/2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have ht := (div_lt_iff₀ hε).mp hl
    have ht' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl'
    field_simp
    linarith only [ht]
  refine ⟨2*l, by omega, even_two_mul _, fun M hM => ?_⟩
  exact (packet_bound hK hF (by omega : 0 < 2*l) hM (h _)).trans
    (by linarith only [hu])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
