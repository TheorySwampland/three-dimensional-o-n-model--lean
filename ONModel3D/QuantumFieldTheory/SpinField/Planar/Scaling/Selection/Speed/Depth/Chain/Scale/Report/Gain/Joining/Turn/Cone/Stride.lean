module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Weight

/-! The same coefficient error bound on the smaller windows survives every increase of the simulation depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open Filter
open scoped Topology
variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A} {v : A → ℂ → ℂ}

theorem Weights.accelerate (h : Weights T v) (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n) :
    Weights (fun n => T (f n)) v := by
  have ht : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  intro k
  obtain ⟨C,hC,c,hc,he⟩ := h k
  refine ⟨C,hC,c,hc,?_⟩
  filter_upwards [ht.eventually he] with N hN n hn x hx w
  have hb : (N:ℝ) ≤ f N := by exact_mod_cast hf N
  exact (hN n (hn.trans (hf N)) x hx w).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr hc.le))) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
