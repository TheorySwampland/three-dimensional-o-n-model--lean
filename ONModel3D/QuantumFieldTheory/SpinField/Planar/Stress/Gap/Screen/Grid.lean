module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive

/-!
# Screening by separated blocks of longitudinal field

Averages over separated subsets give a single sparse profile for each
pair of endpoint strengths. Restoring all possible field locations
then supplies a common profile, independent of both endpoint fields.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ}

def factor (M : ℕ) : ℝ :=
  Real.sqrt Critical.slidingConstant * (2 * (M:ℝ)^5)^3

theorem factor_pos (hM : 0 < M) : 0 < factor M := by
  have := Critical.slidingConstant_pos
  unfold factor
  positivity

theorem profile (hν : IsFreeBoundaryState betaChi ν) (h : Scale r (M*r) R)
    (hu : R ≤ 2 * M^5 * r) :
    Pressure.Profile ν (factor M) R (full R (dose ν (M*r))) := by
  have hδ := dose_pos hν h.block
  have hm := h.block
  have hh := h.large
  have hf := Dose.unit_scale hν hm (show M*r ≤ R by omega)
  have h₁ : R ≤ 2 * M^5 * (M*r) :=
    hu.trans (Nat.mul_le_mul_left _ (Nat.cast_le.mp h.le))
  have hb : (R:ℝ) / ↑(M*r:ℕ) ≤ 2 * (M:ℝ)^5 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
    exact_mod_cast h₁
  have h₂ := Report.unit_pos hν h.block
  have h₃ := Report.unit_pos hν h.radius
  have hu' : dose ν (M*r) ≤ factor M / Report.unit ν R := by
    rw [dose, div_le_div_iff₀ h₂ h₃, one_mul]
    refine hf.trans ?_
    unfold factor
    gcongr
  refine ⟨fun _ => ite_nonneg hδ.le le_rfl, fun _ hx => ite_eq_right hx, fun x => ?_⟩
  unfold full
  split
  · exact hu'
  exact hδ.le.trans hu'

theorem Local.small (h : Local ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) : Positive.Small ν := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨A,hA,ha⟩ := cheap_response hν ht
  intro ε hε
  obtain ⟨M,hM,hcost⟩ : ∃ M : ℕ, 128 ≤ M ∧ price C A / M ≤ ε :=
    ((eventually_ge_atTop 128).and
      (((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (price C A)).eventually
        (ge_mem_nhds hε))).exists
  have hm : 0 < M := by omega
  have hg := width_grows hM
  have hb : Tendsto (fun R => M * width M R) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_mul_of_pos_left _ hm) hg
  refine ⟨factor M, factor_pos hm, ?_⟩
  filter_upwards [hg.eventually (eventually_gt_atTop 0), hg.eventually (hc M hM),
    hb.eventually ha] with R hr hread hchoose
  have hs := width_scale hM hr
  have hu := width_upper hM hr
  refine ⟨_, profile hν hs hu, fun o t ht' => ?_⟩
  obtain ⟨S,hS,hcheap⟩ := hchoose R hs.large o t ht'
  exact (whole_bound hν hs hM (Nat.mul_div_le _ _) hu hS hA.le hC.le hread o ht'
    hcheap).trans hcost

theorem Local.pressure (h : Local ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) : Pressure.Small ν :=
  Positive.small ht (h.small hν ht)

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
