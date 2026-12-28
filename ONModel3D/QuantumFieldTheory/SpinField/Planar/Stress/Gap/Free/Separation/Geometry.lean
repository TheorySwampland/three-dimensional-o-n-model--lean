module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Definition

/-! # Uniform room for all fixed legs near one moving insertion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

open Motion

variable {p : Space}

private theorem nonpole (hg : Generic p a) (i j : Fin m) :
    a j + -a i ≠ -p := by
  intro he
  exact hg i j (by rw [← neg_inj,neg_sub,sub_eq_add_neg]; exact he)

private theorem moving (hg : Generic p a) (i j : Fin m) :
    Tendsto (fun t => original p a t j) (𝓝[≠] (-a i)) (𝓝 (original p a (-a i) j)) := by
  have ht : Tendsto (fun t : Space => t) (𝓝[≠] (-a i)) (𝓝 (-a i)) :=
    nhdsWithin_le_nhds
  have hn : a j + -a i + p ≠ 0 := fun he =>
    nonpole hg i j (eq_neg_of_add_eq_zero_left he)
  have hu := (tendsto_const_nhds (x := (0:Space))).inversion
    (tendsto_const_nhds (x := (1:ℝ))) ((ht.const_add (a j)).add_const p) hn
  exact ((Tier.turn p).continuous.continuousAt.tendsto.comp hu).const_sub p

private theorem distinct (ha : Motion.Admissible p a) (t : Space) :
    Function.Injective (original p a t) := by
  intro i j he
  exact ha.injective (add_right_cancel (from_injective p he))

private theorem origin (hp : ‖p‖ = 1) (i : Fin m) : original p a (-a i) i = 0 := by
  simp only [original, Function.comp_apply, translated, add_neg_cancel, from_zero hp]

private theorem positive (hp : ‖p‖ = 1) (i : Fin m) :
    ∀ᶠ t in 𝓝[≠] (-a i), 0 < ‖original p a t i‖ := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine norm_pos_iff.mpr fun he => ht ?_
  exact eq_neg_of_add_eq_zero_right (from_injective p (he.trans (from_zero hp).symm))

/-- Only the chosen point can meet the first insertion. The other
separations stay uniformly positive throughout a punctured neighborhood. -/
theorem room (hp : ‖p‖ = 1) (ha : Motion.Admissible p a) (hg : Generic p a)
    (i : Fin m) {R : ℝ} (hR : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ d < R ∧ 40*d < 1 ∧ ∀ᶠ t in 𝓝[≠] (-a i),
      0 < ‖original p a t i‖ ∧ ‖original p a t i‖ < 1 ∧
      (∀ j, j ≠ i → 40*d < ‖original p a t j‖) ∧
      (∀ j, 40*d < dist (original p a t j) p) ∧
      (∀ j k, j ≠ k → 40*d < dist (original p a t j) (original p a t k)) := by
  have ht : Tendsto (fun d : ℝ => 40*d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id] using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul 40
  let b := original p a (-a i)
  have h₁ : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j, j ≠ i → 40*d < ‖b j‖ := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun h => ht.eventually_lt_const ?_
    exact norm_pos_iff.mpr fun he => h (distinct ha _ (he.trans (origin hp i).symm))
  have h₂ : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j, 40*d < dist (b j) p := by
    refine eventually_all.mpr fun j => ht.eventually_lt_const (dist_pos.mpr ?_)
    exact fun he => nonpole hg i j (from_injective p (he.trans (from_pole p).symm))
  have h₃ : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k → 40*d < dist (b j) (b k) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr fun h =>
      ht.eventually_lt_const (dist_pos.mpr ((distinct ha _).ne h))
  obtain ⟨d,⟨hd,hd'⟩,he,h₁',h₂',h₃'⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0,
    d ∈ Set.Ioo 0 R from Ioo_mem_nhdsGT hR).and
    ((ht.eventually_lt_const zero_lt_one).and (h₁.and (h₂.and h₃)))).exists
  refine ⟨d,hd,hd',he,(positive hp i).and (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))⟩
  · exact (moving hg i i).norm.eventually_lt_const (by rw [origin hp i,norm_zero]; exact zero_lt_one)
  · exact eventually_all.mpr fun j => eventually_all.mpr fun h =>
      (moving hg i j).norm.eventually_const_lt (h₁' j h)
  · exact eventually_all.mpr fun j =>
      ((moving hg i j).dist tendsto_const_nhds).eventually_const_lt (h₂' j)
  · exact eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr fun h =>
      ((moving hg i j).dist (moving hg i k)).eventually_const_lt (h₃' j k h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
