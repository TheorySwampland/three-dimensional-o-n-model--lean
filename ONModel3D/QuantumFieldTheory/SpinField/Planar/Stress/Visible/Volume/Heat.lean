module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Trace

/-!
# Large time heat trace

A counting bound A b^(2p) gives an explicit geometric estimate for
all orthonormal families at every time greater than 2 log b.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t b A τ : ℝ}
    {ι : Type*} {e : ι → Space G Δ}

theorem trace_geometric (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (hb : 1 ≤ b)
    (hf : ∀ p : ℝ, FiniteDimensional ℝ (Band G Δ p) ∧
      (Module.finrank ℝ (Band G Δ p) : ℝ) ≤ A * b^(2*p))
    (ht : 0 < t) (hu : t*b^2 < 1) (he : Orthonormal ℝ e) :
    Summable (fun i => ⟪e i,flow G Δ t (e i)⟫_ℝ) ∧
      (∑' i, ⟪e i,flow G Δ t (e i)⟫_ℝ) ≤ A * b^2 / (1-t*b^2) := by
  have hb' := zero_le_one.trans hb
  have ht' := (le_mul_of_one_le_right ht.le (one_le_pow₀ hb)).trans_lt hu
  have hs := (hasSum_geometric_of_lt_one (mul_nonneg ht.le (sq_nonneg b)) hu).mul_left (A*b^2)
  rw [div_eq_mul_inv,← hs.tsum_eq]
  refine trace_le hc ho ht ht' (fun p => (hf p).1) ?_ hs.summable he
  intro j
  refine (mul_le_mul_of_nonneg_left (hf _).2 (pow_nonneg ht.le j)).trans_eq ?_
  rw [Real.rpow_mul_natCast hb',Real.rpow_two,pow_succ,mul_pow]
  ring

theorem heat_trace (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (hb : 1 ≤ b)
    (hf : ∀ p : ℝ, FiniteDimensional ℝ (Band G Δ p) ∧
      (Module.finrank ℝ (Band G Δ p) : ℝ) ≤ A * b^(2*p))
    (hτ : 2 * Real.log b < τ) (he : Orthonormal ℝ e) :
    Summable (fun i => ⟪e i,flow G Δ (Real.exp (-τ)) (e i)⟫_ℝ) ∧
      (∑' i, ⟪e i,flow G Δ (Real.exp (-τ)) (e i)⟫_ℝ) ≤
        A * b^2 / (1-Real.exp (-τ)*b^2) := by
  refine trace_geometric hc ho hb hf (Real.exp_pos _) ?_ he
  have h : Real.exp (2 * Real.log b) = b^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log (zero_lt_one.trans_le hb),sq]
  rw [← h,← Real.exp_add,Real.exp_lt_one_iff]
  rw [add_comm,← sub_eq_add_neg]
  exact sub_neg.mpr hτ

theorem trace_of_estimate (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (h : Endpoint.Estimate (spin G) Δ) (hτ : 2 * Real.log 256 < τ)
    (he : Orthonormal ℝ e) :
    Summable (fun i => ⟪e i,flow G Δ (Real.exp (-τ)) (e i)⟫_ℝ) := by
  obtain ⟨C,_,hf⟩ := bands_of_estimate hc ho h
  exact (heat_trace hc ho (by norm_num : (1 : ℝ) ≤ 256) hf hτ he).1


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
