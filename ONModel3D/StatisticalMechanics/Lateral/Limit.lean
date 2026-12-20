module

public import ONModel3D.StatisticalMechanics.Lateral.Root
public import ONModel3D.StatisticalMechanics.Lateral.Buffer

/-! Transfer bounds at a fixed insertion interval pass to every long
column limit, as in os/vector/surface.md, lines 78–88. Both buffers
grow with the half-length of the column, up to fixed offsets. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory Prism
open scoped Topology

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {B : Finset Site}
  {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem Long.integral_le (h : Long β k B μ) (hβ : 0 ≤ β) (s : ℤ) (n : ℕ)
    (F : C(SpinConfiguration N, ℝ)) (c : ℝ)
    (hb : ∀ (i j : ℕ) (τ : SpinConfiguration N),
      (∫ σ, F σ ∂(volumeLaw β (column k B (s-i) (i+n+j)) 0 τ).toMeasure) ≤
        buffer (spin N B hβ) i j n * c) :
    (∫ σ, F σ ∂μ.toMeasure) ≤ c := by
  obtain ⟨τ, hc⟩ := h
  obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp hc
  let M := s.natAbs + n
  let a := ((M : ℤ) + s).toNat
  let b := ((M : ℤ) - s - n).toNat
  have hl := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto μ).comp hu
  have hr := ((tendsto_buffer (spin N B hβ) a b n).comp (tendsto_sub_atTop_nat M)).mul_const c
  rw [one_mul] at hr
  refine le_of_tendsto_of_tendsto hl (hr.mono_left hU) ?_
  filter_upwards [(eventually_ge_atTop M).filter_mono hU] with m hm
  have hs : s - ((m-M+a : ℕ) : ℤ) = -(m : ℤ) := by unfold a; omega
  have hn : m-M+a+n+(m-M+b) = 2*m := by unfold a b; omega
  simpa only [Function.comp_apply, hs, hn] using! hb (m-M+a) (m-M+b) τ

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
