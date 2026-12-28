module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Vanish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Value

/-!
# Replacing one bond in a mixed word

The other insertions are bonds or spins at positive distance. Their
predictions at one common physical radius are bounded. The prediction
of the error is small there, so the comparison of separated boxes gives
the continuum pair as the limit for the bond.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open PointSplitting (displacement reach)
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report (SingleBox)
open Lattice.Bound (IsLimit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {i : Fin 3} {q k : ℕ}
    {H : Mixed} {n m : ℕ} {a : ℕ → Spacing} {p : ℕ → ℕ} {ρ ε : ℝ} {l : Fin n → Label}

/-- A bond in a coordinate direction or a spin component. -/
def Basic (l : Label) : Prop := (∃ c : Fin 2, l = spin c) ∨ ∃ i : Fin 3, l = vector i

/-- The reading of a label at the origin. -/
def local₀ (z : Spacing → Spacing) (b : Spacing) (l : Label) : Observable := observable z b l 0

theorem observable_translate (z : Spacing → Spacing) (b : Spacing) (l : Label) (x : Site)
    (σ : SpinConfiguration 2) : observable z b l x σ =
      local₀ z b l (QFTInfra.Lattice.MaximalCorrelation.translate x σ) := by
  rcases l with v | ⟨_, u⟩
  · simp only [local₀, observable, spinValue, QFTInfra.Lattice.MaximalCorrelation.translate,
      add_zero]
  · simp only [local₀, observable, Current.bond, StatisticalMechanics.Stiffness.current,
      QFTInfra.Lattice.MaximalCorrelation.translate, add_zero, zero_add]

theorem local_bounded (z : Spacing → Spacing) (b : Spacing) (l : Label) :
    IsBoundedObservable (local₀ z b l) := .of_continuous (continuous_observable z b l 0)

theorem local_vector (z : Spacing → Spacing) (b : Spacing) (i : Fin 3) :
    local₀ z b (vector i) = (b.val⁻¹ ^ 2) • PointSplitting.directed (axis i) := by
  funext σ
  have h := PointSplitting.current_origin z b (axis i) 0 σ
  have hσ : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ :=
    funext fun u => congrArg σ (zero_add u)
  rw [hσ] at h
  exact h

theorem local_spin (z : Spacing → Spacing) (b : Spacing) (c : Fin 2) :
    local₀ z b (spin c) = fun σ => (z b).val * (σ 0).val c :=
  funext fun σ => spin_apply z b c 0 σ

theorem local_support (z : Spacing → Spacing) (b : Spacing) {l : Label} (hl : Basic l) :
    DependsOn (local₀ z b l) (box 1 : Set Site) := by
  intro σ τ hs
  rcases hl with ⟨c, rfl⟩ | ⟨i, rfl⟩
  · simp only [local_spin, hs 0 (PointSplitting.zero_mem_box _)]
  · simp only [local_vector, Pi.smul_apply, PointSplitting.directed_local (axis i) hs]

theorem local_prediction (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist)
    (hz : SpinPrediction z) (ha : Vanishing a) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) {l : Label} (hl : Basic l) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ k in atTop, prediction (local₀ z (a k) l) (p k) ≤ E := by
  rcases hl with ⟨c, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨E, hE, h⟩ := hz a p ρ ha hρ hp
    exact ⟨E, hE.le, h.mono fun k hk => by rw [local_spin]; exact hk c⟩
  · obtain ⟨E, h⟩ := PointSplitting.directed_eventually_bounded
      (Lattice.Bound.boundedPrediction hν ht) hρ hp (axis i)
    exact ⟨|E|, abs_nonneg _, h.mono fun k hk => by
      rw [local_vector]; exact hk.trans (le_abs_self E)⟩

/-- Integer parts of a fixed fraction have the expected physical size. -/
theorem fraction_limit (ha : Vanishing a)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) (hm : 0 < m) :
    Tendsto (fun k => (a k).val * ((p k / m : ℕ) : ℝ)) atTop (𝓝 (ρ / m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hu := hp.div_const (m : ℝ)
  have hl := hu.sub ha
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun k => ?_) fun k => ?_
  · have h₀ : 0 < (a k).val := (a k).property
    have h₁ : (p k : ℝ) / m < ((p k / m : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hmR]
      have := Nat.lt_div_mul_add (a := p k) hm
      have h₂ : p k < (p k / m + 1) * m := by rw [add_one_mul]; exact this
      exact_mod_cast h₂
    change (a k).val * (p k : ℝ) / m - (a k).val ≤ _
    rw [mul_div_assoc]
    nlinarith
  · change _ ≤ (a k).val * (p k : ℝ) / m
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le (a k).property.le

theorem ends_eventually {c : Point 2} {y : Config 2 n} (hc : Function.Injective (Fin.cons c y))
    (i : Fin 3) : ∀ᶠ h in 𝓝[>] (0 : ℝ), Function.Injective
      (Fin.cons (c - h • axis i) (Fin.cons (c + h • axis i) y)) := by
  obtain ⟨hy, hi⟩ := Fin.cons_injective_iff.mp hc
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hh.smul_const (axis (d := 2) i)
  rw [zero_smul] at ht
  have h₁ : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j, c - h • axis i ≠ y j := by
    refine eventually_all.mpr fun j => ?_
    have hs := (tendsto_const_nhds (x := c)).sub ht
    rw [sub_zero] at hs
    exact hs.eventually_ne fun he => hy ⟨j, he.symm⟩
  have h₂ : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j, c + h • axis i ≠ y j := by
    refine eventually_all.mpr fun j => ?_
    have hs := (tendsto_const_nhds (x := c)).add ht
    rw [add_zero] at hs
    exact hs.eventually_ne fun he => hy ⟨j, he.symm⟩
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with h h₁ h₂ h₀
  have h₀ : 0 < h := h₀
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_, hi⟩⟩
  · rintro ⟨j, hj⟩
    revert hj
    refine Fin.cases (fun hj => ?_) (fun j hj => h₁ j hj.symm) j
    simp only [Fin.cons_zero] at hj
    have he := congrFun hj i
    simp [axis] at he
    linarith
  · rintro ⟨j, hj⟩
    exact h₂ j hj.symm

/-- The bond is the limit of the pair with all other insertions fixed. -/
theorem bond_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hA : SingleAgrees ν z G) (hG : ExtendsSpin K G)
    (hU : Multiple.HasUniformSplitting G Δ B) (hH : IsLimit ν z a H) (ha : Vanishing a)
    (i : Fin 3) (hl : ∀ j, Basic (l j)) {c : Point 2} {y : Config 2 n}
    (hc : Function.Injective (Fin.cons c y)) :
    ∃ ρ : ℝ, 0 < ρ ∧ Tendsto (fun m : ℕ => Multiple.splitPair H Δ B (ρ / m) (axis i) c l y) atTop
      (𝓝 (H (n + 1) (Fin.cons (vector i) l) (Fin.cons c y))) := by
  let Y : Config 2 (n + 1) := Fin.cons c y
  let x (k : ℕ) : Fin (n + 1) → Site := Scaling.Collision.cell (a k) ∘ Y
  have hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 Y) :=
    Lattice.Bound.tendsto_cell ha tendsto_const_nhds
  obtain ⟨ρ, hρ, p, C, hC, hp, hb⟩ := boxComparison hν (wall_of_twist hν ht) ha (n + 1) x Y hc hx
  have hz := spin_of_twist hν hS h ht
  choose E hE he using fun j => local_prediction hν ht hz ha hρ hp (hl j)
  let P := ∏ j, E j
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => hE j
  have hpt := tendsto_radius_steps ha hρ hp
  refine ⟨ρ, hρ, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let e := ε / 2 / (C * P + 1) * (ρ / 2) ^ 2
  have hepos : 0 < e := by unfold e; positivity
  obtain ⟨N, hN⟩ := prediction_vanishes hν hS h ht hs hA hG hU i hepos
  have hsmall : Tendsto (fun m : ℕ => ρ / (m : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono fun m hm => div_pos hρ (by exact_mod_cast hm)⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
    hsmall.eventually (ends_eventually hc i)] with m hm hm0 hi
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hlim := error_limit hν hS h hH ha (div_pos hρ hmR) (fraction_limit ha hp hm0) B i hc hi
    (l := l) (x := fun k => x k 0) (s := fun k => Fin.tail (x k))
    (tendsto_pi_nhds.mp hx 0) (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hx j.succ)
  have hq : Tendsto (fun k => p k / m) atTop atTop :=
    (Nat.tendsto_div_const_atTop hm0.ne').comp hpt
  have hbound : ∀ᶠ k in atTop,
      |insertion ν z (a k) (error ν B i (p k / m)) l (x k 0) (Fin.tail (x k))| ≤ ε / 2 := by
    filter_upwards [hb, eventually_all.mpr he, hpt.eventually_ge_atTop 1,
      hq.eventually_ge_atTop 1,
      PointSplitting.physical_bound hρ hp (hpt.eventually (hN m hm))] with k hb he h1 hq1 hphys
    let X : Fin (n + 1) → Observable := Fin.cons (((a k).val⁻¹ ^ 2) • error ν B i (p k / m))
      fun j => local₀ z (a k) (l j)
    have hw := hb X
      (Fin.cases ((error_bounded ν B i _).smul _) fun j => local_bounded z (a k) (l j))
      (Fin.cases (fun σ τ hs' => congrArg ((a k).val⁻¹ ^ 2 * ·)
          (dependsOn_box_mono (Nat.div_le_self _ _) (error_local ν B i hq1) hs'))
        fun j => dependsOn_box_mono h1 (local_support z (a k) (hl j)))
    have heq : insertion ν z (a k) (error ν B i (p k / m)) l (x k 0) (Fin.tail (x k)) =
        ∫ σ, ∏ j, X j (QFTInfra.Lattice.MaximalCorrelation.translate (x k j) σ) ∂ν.toMeasure := by
      rw [insertion, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      simp only [Fin.prod_univ_succ, X, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul,
        observable_translate, Fin.tail, mul_assoc]
    rw [heq]
    refine hw.trans ?_
    rw [Fin.prod_univ_succ]
    have hprod : ∏ j, prediction (X (Fin.succ j)) (p k) ≤ P :=
      Finset.prod_le_prod₀ (fun j _ => prediction_nonneg _ _) fun j _ => he j
    have hfirst : prediction (X 0) (p k) ≤ ε / 2 / (C * P + 1) := by
      refine hphys.trans_eq ?_
      unfold e
      field_simp
    calc
      _ ≤ C * (ε / 2 / (C * P + 1) * P) := mul_le_mul_of_nonneg_left
        (mul_le_mul hfirst hprod (Finset.prod_nonneg fun j _ => prediction_nonneg _ _)
          (by positivity)) hC.le
      _ = ε / 2 * (C * P / (C * P + 1)) := by ring
      _ ≤ ε / 2 := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith))
  have hfin := le_of_tendsto hlim.abs hbound
  rw [dist_comm, Real.dist_eq]
  exact hfin.trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace
end
