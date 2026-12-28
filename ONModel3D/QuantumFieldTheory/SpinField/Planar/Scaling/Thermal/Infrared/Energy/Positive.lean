module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Cost

/-! The energy mesh is refined after removing its upper cutoff. The
orthogonal slice masses sum to a single cost at the initial radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Geometry Stress.Insertion
open Stress.Insertion.Radial Filter MeasureTheory Matrix
open Trigonometric (Equivariant)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit align)
open Crossing.Mobius (point)
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p a b t : ℝ}
    {W : Submodule ℝ (Space G Δ)} {F : Point 2 → Space G Δ}
    {x y : Space G Δ} {Q : Tensor}
variable {e δ ε : ℝ} {ι : Type*} {s : Finset ι} {d r : ι → ℝ} {z : ι → ℂ}

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

theorem sample_split (ht : Test s d r z e) (hab : a ≤ b) (F : Point 2 → Space G Δ) :
    sample s d r z (project hc hb b F) =
      sample s d r z (project hc hb a F) + sample s d r z (piece hc hb a b F) := by
  rw [sample,sample,sample,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pairing hc hb hab (ht.radius hi),mul_add]

theorem mesh (h : Family W F e) (ht : Test s d r z e) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (he : ∀ i ∈ s, 1 - ((r i)^δ)^2 ≤ ε^2) (n : ℕ) :
    let U := project hc hb (n*δ) F
    0 ≤ sample s d r z U + ((∑ i ∈ s, |d i|) * ε) * ‖U unitAxis‖^2 := by
  induction n with
  | zero =>
    have hz : project hc hb 0 F unitAxis = 0 :=
      h.sector.low zero_lt_one (cut_mem hc hb _ _)
        (cut_invariant hc hb _ h.closed h.stable (h.mem _ axis_unit))
    simp [sample,hz]
  | succ n ih =>
    have ha : 0 ≤ (n:ℝ)*δ := by positivity
    have hh := cost hc hb h ht ha hδ hε he
    have hab : (n:ℝ)*δ ≤ n*δ+δ := le_add_of_nonneg_right hδ
    dsimp only
    rw [Nat.cast_succ,add_mul,one_mul,sample_split hc hb ht hab,square hc hb hab,mul_add]
    linarith only [ih,hh]

theorem sample_limit (ht : Test s d r z e) (hδ : 0 < δ) (F : Point 2 → Space G Δ) :
    Tendsto (fun n : ℕ => sample s d r z (project hc hb (n*δ) F)) atTop
      (𝓝 (sample s d r z F)) :=
  tendsto_finsetSum _ fun i hi =>
    (tendsto_pair hc hb hδ (ht.positive i hi) (ht.small i hi) _ _).const_mul (d i)

include hc hb in
theorem positive (h : Family W F e) (ht : Test s d r z e) : 0 ≤ sample s d r z F := by
  let B := ∑ i ∈ s, |d i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hl : Tendsto (fun ε : ℝ => sample s d r z F + (B * ε) * ‖F unitAxis‖^2)
      (𝓝[>] 0) (𝓝 (sample s d r z F)) := by
    have ht' : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul,add_zero] using
      ((ht'.const_mul B).mul_const (‖F unitAxis‖^2)).const_add (sample s d r z F)
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨δ,hδ,he⟩ := exists_width s r (fun _ hi => ht.radius hi) hε
  refine ge_of_tendsto' ((sample_limit hc hb ht hδ F).add_const _) fun n => ?_
  refine (mesh hc hb h ht hδ.le hε.le he n).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (cut_norm hc hb _ (F unitAxis)) 2)
    (mul_nonneg hB hε.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy
end
