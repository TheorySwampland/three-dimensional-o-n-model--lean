module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Radii
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Bound

/-! # A common initial prediction bound for the source and magnetic spectators -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

section

open StatisticalMechanics
open Gap.Compact (ApartAt)

variable {n : ℕ → ℕ} {m : ℕ} {x : ℕ → Fin m → Site} {y : Config 2 m}
    {ρ R : ℝ} {X : ℕ → Fin m → Observable}

/-- One fixed physical support radius with a bounded free prediction. -/
def Priced (n : ℕ → ℕ) (F : ℕ → Observable) : Prop :=
  ∃ R U : ℝ, 0 < R ∧ 0 < U ∧ ∀ᶠ j in atTop,
    IsBoundedObservable (F j) ∧ DependsOn (F j) (box ⌊R*n j⌋₊ : Set Site) ∧
      prediction (F j) ⌊R*n j⌋₊ ≤ U

theorem separate (hy : Function.Injective y) :
    ∃ ρ : ℝ, 0 < ρ ∧ Pairwise fun i k => 10 * (ρ + ρ) < dist (y i) (y k) := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i k, i ≠ k → 10 * (t + t) < dist (y i) (y k) := by
    have ht : Tendsto (fun t : ℝ => 10 * (t + t)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_add,mul_zero] using (h0.add h0).const_mul 10
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases hik : i = k
    · exact .of_forall fun _ h => (h hik).elim
    exact (ht.eventually_lt_const (dist_pos.mpr (hy.ne hik))).mono fun _ h _ => h
  obtain ⟨ρ,hρ,hs⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hh).exists
  exact ⟨ρ,hρ,fun _ _ h => hs _ _ h⟩

theorem site_norm (a : Spacing) (x : Site) : ‖position a x‖ = a.val * ‖x‖ :=
  norm_sample_site a x

/-- All the enlarged source boxes fit strictly inside one prediction cube
once the mesh is fine enough. -/
theorem enclose (hn : Tendsto n atTop atTop) (hρ : 0 < ρ)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ i,
      move (x j i) (box (4*⌊ρ*n j⌋₊)) ⊆ box (⌊R*n j⌋₊ - 1) := by
  obtain ⟨E,hE⟩ := Finite.exists_le fun i => ‖y i‖
  let R := |E| + 4*ρ + 1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R,hR,eventually_all.mpr fun i => ?_⟩
  have h := (tendsto_pi_nhds.mp hx i).norm.add ((PointSource.fraction_limit hn hρ).const_mul 4)
  have hr : ‖y i‖ + 4*ρ < R := by unfold R; linarith only [hE i,le_abs_self E]
  filter_upwards [h.eventually_lt (PointSource.fraction_limit hn hR) hr]
    with j hj z hz
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
  change x j i + v ∈ box (⌊R * n j⌋₊ - 1)
  have hs : ‖x j i‖ + 4 * (⌊ρ*n j⌋₊ : ℝ) < (⌊R*n j⌋₊ : ℝ) := by
    apply (mul_lt_mul_iff_right₀ (mesh (n j)).property).mp
    rw [mul_add,← site_norm,mul_left_comm _ 4]
    exact hj
  have hu := mem_box_norm.mp hv
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  have ht := (norm_add_le (x j i) v).trans_lt ((add_le_add le_rfl hu).trans_lt hs)
  have hh (k : Fin 3) := (norm_le_pi_norm (x j i + v) k).trans_lt ht
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
  have ha := hh k
  rw [Int.norm_eq_abs] at ha
  have hg : |(x j i + v) k| < (⌊R*n j⌋₊ : ℤ) := by exact_mod_cast ha
  have hb := abs_lt.mp hg
  omega

theorem family_priced (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y))
    (hρ : 0 < ρ) (hsep : Pairwise fun i k => 10 * (ρ + ρ) < dist (y i) (y k))
    (hb : ∀ j i, IsBoundedObservable (X j i))
    (hs : ∀ᶠ j in atTop, ∀ i, DependsOn (X j i) (box ⌊ρ*n j⌋₊ : Set Site))
    (hp : ∀ i, ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, prediction (X j i) ⌊ρ*n j⌋₊ ≤ A) :
    Priced n (fun j => boxWord (x j) (X j)) := by
  let q (j : ℕ) (_ : Fin m) := ⌊ρ*n j⌋₊
  obtain ⟨R,hR,he⟩ := enclose hn hρ hx
  obtain ⟨C,hC,hc⟩ := WallGate.cost_inner ht
  choose A hA ha using hp
  have hu := Compact.eventually_apartAt (a := mesh ∘ n) (x := x) (q := q)
    (r := fun _ => ρ) hsep hx (fun _ => PointSource.fraction_limit hn hρ)
  refine ⟨R,C^m * ∏ i, A i,hR,mul_pos (pow_pos hC _) (Finset.prod_pos (fun i _ => hA i)),?_⟩
  filter_upwards [he,hs,hu,(fraction_grows hn hρ).eventually_ge_atTop 2,
    (fraction_grows hn hR).eventually_gt_atTop 0,eventually_all.mpr ha]
    with j hRj hsj huj hq hR' haj
  refine ⟨Transfer.group_bounded (hb j) (x j) _, ?_,
    (product_price huj (fun _ => by unfold q; omega) hR' hRj hC
      (fun _ => hc _ hq) (hb j) hsj).trans ?_⟩
  · intro σ τ heq
    refine Finset.prod_congr rfl fun i _ => hsj i fun v hv => heq (x j i + v) ?_
    exact Critical.Cut.box_subset (Nat.sub_le _ _) (hRj i ((mem_move _ v).mpr
      (Critical.Cut.box_subset (by omega) hv)))
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg ..) (fun i _ => haj i))
    (pow_nonneg hC.le _)

end

section

open Construction.ContactGrid (spinWord)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem word_price (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y)) :
    Priced n (fixedWord Z z l y) := by
  let ξ (j : ℕ) : Fin (m+1) → Site := Fin.cons 0 (meshSite (n j-1) ∘ y)
  let V := Z.source
  have he : fixedWord Z z l y = fun j => boxWord (ξ j) (V.slots z l j) := by
    funext j σ
    have ht : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
      funext v
      simp [QFTInfra.Lattice.MaximalCorrelation.translate]
    simp only [fixedWord,Pi.mul_apply,boxWord,Visitor.probe,ξ,V, PointSource.slots,
      Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,ht,Transfer.magnetic,spinWord,
      QFTInfra.Lattice.MaximalCorrelation.translate,add_zero,Function.comp_apply,Local.source]
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 (withCenter y)) := by
    have h0 (a : Spacing) : position a 0 = 0 := by funext i; simp [position]
    simp only [ξ,Stencil.position_cons,h0]
    exact (Compact.withCenter_analytic _).continuousAt.tendsto.comp
      (((tendsto_meshConfig y).comp (tendsto_sub_atTop_nat 1)).comp hn)
  obtain ⟨ρ,hρ,hsep⟩ := separate hy
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hp := PointSource.fraction_limit hn hρ
  rw [he]
  refine family_priced ht hn hx hρ hsep (V.slots_bounded z l) ?_ ?_
  · filter_upwards [V.support_fraction hρ] with j hj i
    exact dependsOn_box_mono hj (V.slots_support z l j i)
  intro i
  cases i using Fin.cases with
  | zero => exact hd.source.bounded_at_radius hn ht hρ hp
  | succ i =>
    obtain ⟨C,hC,hc⟩ := spin_of_twist hν hS h ht _ _ _ ha hρ hp
    exact ⟨C,hC,hc.mono fun _ h' => h' (l i)⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
