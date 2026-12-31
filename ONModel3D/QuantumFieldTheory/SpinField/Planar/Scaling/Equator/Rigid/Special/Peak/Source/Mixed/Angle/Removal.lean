module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Limit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville

/-! Descend in the order of the regularizing power by taking a
single derivative at the puncture. The value away from the puncture
is the ordinary divided difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {n : ℕ} {c : ℂ}

theorem Slice.drop (h : Slice f)
    (ht : Tendsto (weighted f (n+1)) (𝓝[≠] 0) (𝓝 0)) :
    ∃ a, Tendsto (weighted f n) (𝓝[≠] 0) (𝓝 a) := by
  have h₀ : weighted f (n+1) 0 = 0 := by simp [weighted]
  have hc : ContinuousAt (weighted f (n+1)) 0 := by
    apply continuousWithinAt_compl_self.mp
    rw [ContinuousWithinAt,h₀]
    exact ht
  have hh : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ (weighted f (n+1)) z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (differentiableAt_id.pow _).mul (h.holomorphic hz).differentiableAt
  have ha := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hh hc
  refine ⟨_, (hasDerivAt_iff_tendsto_slope.mp ha.differentiableAt.hasDerivAt).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  rw [slope_def_module,h₀,sub_zero,sub_zero,smul_eq_mul,weighted,weighted,pow_succ',
    mul_assoc,inv_mul_cancel_left₀ hz']

theorem Slice.remove (h : Slice f) (ha : LocalPositive (fun x => f x))
    (hd : LocalPositive (diagonal f)) (n : ℕ)
    (ht : ∃ a, Tendsto (weighted f n) (𝓝[≠] 0) (𝓝 a)) :
    ∃ a, Tendsto (angular f) (𝓝[≠] 0) (𝓝 a) := by
  induction n with
  | zero =>
    have he : weighted f 0 = angular f := funext fun z => by rw [weighted,pow_zero,one_mul]
    rwa [he] at ht
  | succ n ih =>
    obtain ⟨a,hu⟩ := ht
    rw [h.vanish ha hd (Nat.succ_pos n) hu] at hu
    exact ih (h.drop hu)

theorem Slice.entire (h : Slice f) (ht : Tendsto (angular f) (𝓝[≠] 0) (𝓝 c)) :
    Differentiable ℂ (Function.update (angular f) 0 c) := by
  have hu {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ (Function.update (angular f) 0 c) z := by
    have he : Function.update (angular f) 0 c =ᶠ[𝓝 z] angular f :=
      (eventually_ne_nhds hz).mono fun _ hw => Function.update_of_ne hw _ _
    exact he.differentiableAt_iff.mpr (h.holomorphic hz).differentiableAt
  intro z
  rcases eq_or_ne z 0 with rfl|hz
  · have he : ContinuousAt (Function.update (angular f) 0 c) 0 :=
      continuousAt_update_same.mpr ht
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ he).differentiableAt
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hu hw
  exact hu hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
