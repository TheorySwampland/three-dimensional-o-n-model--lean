module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Extend
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Monotone

/-! A full-sector response determines exactly one vector in the closure
of the real quarter image. Projection onto this real subspace does not
increase the cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (response)
open Refined.Blend (Affine Growth fee)
open Corner.Mix (reading reading_mono reading_nonneg)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {Ω : H} {δ C P : ℝ} {F : H → ℝ}


open UniqueCFT.Modular (Cyclic)
open Filter Set
open scoped Topology

structure Actual (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (F : H → ℝ) (w : H) : Prop where
  in_range : w ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure
  reads : Reads u v F w

variable {u : Cyclic M Ω} {v : Cyclic M.commutant Ω} {w z : H}

theorem Actual.limit (h : Actual u v F w) :
    ∃ Y : ℕ → Row.self M, Tendsto (fun n => Row.quarter u v (Y n)) atTop (𝓝 w) := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp h.in_range
  have he (n : ℕ) : ∃ Y, Row.quarter u v Y = a n := ha n
  choose Y hY using he
  exact ⟨Y,by simpa only [hY] using ht⟩

theorem zero_of_reads (hr : w ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure)
    (he : ∀ X : Row.self M.commutant, (⟪w,Row.opposite u v X⟫_ℂ).re = 0) : w = 0 := by
  have hc : IsClosed {x : H | (⟪w,x⟫_ℂ).re = 0} :=
    isClosed_eq (Complex.continuous_re.comp (continuous_const.inner continuous_id)) continuous_const
  have h₀ : (⟪w,w⟫_ℂ).re = 0 := by
    refine closure_minimal ?_ hc hr
    rintro _ ⟨X,rfl⟩
    obtain ⟨Y,_,hY⟩ := Pass.change_side u v (by rwa [VonNeumannAlgebra.commutant_commutant]) X
    change (⟪w,Row.quarter u v X⟫_ℂ).re = 0
    rw [← hY]
    exact he Y
  rw [show (⟪w,w⟫_ℂ).re = ‖w‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) w] at h₀
  simpa using h₀

theorem Actual.unique (h : Actual u v F w) (h' : Actual u v F z) : w = z := by
  refine sub_eq_zero.mp (zero_of_reads
    ((LinearMap.range (Row.quarter u v)).topologicalClosure.sub_mem h.in_range h'.in_range)
    (fun Y => ?_))
  rw [inner_sub_left,Complex.sub_re,← h.reads Y,← h'.reads Y,sub_self]

theorem Reads.actual (h : Reads u v F z) : ∃ w, ‖w‖ ≤ ‖z‖ ∧ Actual u v F w := by
  obtain ⟨w,Y,hw,ht,hh⟩ := Match.projection u v z
  refine ⟨w,hw,mem_closure_iff_seq_limit.mpr ⟨_,fun n => ⟨Y n,rfl⟩,ht⟩,fun X => ?_⟩
  have he := hh X
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ] at he
  exact (h X).trans he

theorem actual [TopologicalSpace.SeparableSpace H] {m : ℕ}
    (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (g : Growth M Ω D A B P m) (hp : 0 ≤ P) (h : Form.Triple D A B)
    (hi : join (join D A) B ≤ M) :
    ∃ w : H, ‖w‖ ≤ 162*(P+8)*Projection.budget (m+1) ∧ Actual u v (fee D A B Ω) w := by
  obtain ⟨z,hz,he⟩ := measured u v hΩ g hp h hi
  obtain ⟨w,hw,h⟩ := he.actual
  exact ⟨w,hw.trans hz,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
