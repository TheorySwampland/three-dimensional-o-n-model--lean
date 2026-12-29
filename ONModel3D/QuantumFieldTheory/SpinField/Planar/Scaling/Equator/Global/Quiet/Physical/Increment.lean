module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sample
import Mathlib.Tactic.Linarith

/-! Integer symmetric increments of the physical vacuum, tested by
the very same angular distribution and positive time mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter MeasureTheory Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open Plane (entropy)
open Loop (Weight patch)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def increment (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (m k : ℕ) (κ : ℝ) :=
  (amount Ω M (first m k κ ∩ last m k κ) (first m k κ) (last m k κ)).toReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {Ω : H} {P : Net H} {κ T : ℝ} {m k n : ℕ} {η : ℝ × ℝ → ℝ}

theorem gap_one (hκ : κ ∈ Ioo (1:ℝ) 2) : ArcLoop.Gap 1 (thickness κ) := by
  have hp := add_pos (zero_lt_one.trans hκ.1) one_pos
  have h : (κ+1)*thickness κ = 1 := by rw [thickness,mul_one_div,div_self hp.ne']
  have hr : 0 < thickness κ := one_div_pos.mpr hp
  exact ⟨hr,by linarith only [h,hr,mul_lt_mul_of_pos_right hκ.1 hr]⟩

variable [TopologicalSpace.SeparableSpace H]

theorem Observation.arc_limit (q : Observation ν Ω P t)
    (hm : 0 < m) (hk : 0 < k) (ht : k+2 ≤ 12*m)
    (hκ : κ ∈ Ioo (1:ℝ) 2)
    (he : Label Ω (planeNet P) (first m k) (last m k) κ) (u : ℝ) :
    amount Ω (planeNet P) (first m k κ ∩ last m k κ) (first m k κ) (last m k κ) ≠ ⊤ ∧
      Tendsto (fun i => twin (entropy ν) (κ*exp (t i+u)+exp (t i+u)) (exp (t i+u)) m k)
        atTop (𝓝 (increment Ω (planeNet P) m k κ)) := by
  obtain ⟨_,_,hg⟩ := twin_shape hm hk ht
  have h₁ : Nested (first m k) := arc_nested ..
  have h₂ : Nested (last m k) := arc_nested ..
  have h₃ : Facing (first m k κ) (last m k κ) := facing (gap_one hκ) ..
  have h₄ : Facing (last m k κ) (first m k κ) := facing (gap_one hκ) ..
  have h := q.condition hκ h₁ h₂ h₃ h₄ (hg hκ) he u
  exact ⟨h.1,h.2.congr fun i => (twin_eq _ hm hk ht hκ (exp_pos (t i + u))).symm⟩

theorem Observation.increment_test (q : Observation ν Ω P t)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch)
    (hT : 0 ≤ T) (hp : 0 < Loop.Ratio.mass T n)
    (hm : 0 < m) (hk : 0 < k) (ht : k+2 ≤ 12*m) :
    let ρ := Loop.Probe.distribution hw hn
    Integrable (increment Ω (planeNet P) m k) ρ.toMeasure ∧
      Tendsto (fun i => Loop.Probe.test ρ T n (t i) (fun R r => twin (entropy ν) (R+r) r m k))
        atTop (𝓝 (Loop.Ratio.mass T n * ∫ κ, increment Ω (planeNet P) m k κ ∂ρ.toMeasure)) := by
  have hρ := Chart.label hw hn hs
  have hρ' := hρ.mono fun κ h => show κ ∈ Ioo (1/2:ℝ) 2 from
    ⟨lt_trans (by norm_num) h.1,h.2⟩
  obtain ⟨C,hC⟩ := twin_price q.state hm hk ht
  refine test_limit hρ hT hp (C := C) (fun _ => Quiet.twin_cost _ hρ' hm ht) ?_ ?_
  · intro R r hr hR hu
    rw [abs_of_nonneg (twin_nonneg (Plane.strip q.state).submod ..)]
    exact hC R r hr hR hu
  filter_upwards [hρ,label_ae hw hn hs
    (label_exceptional Ω (planeNet P) (first m k) (last m k))] with κ hκ he u
  exact (q.arc_limit hm hk ht hκ he u).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
