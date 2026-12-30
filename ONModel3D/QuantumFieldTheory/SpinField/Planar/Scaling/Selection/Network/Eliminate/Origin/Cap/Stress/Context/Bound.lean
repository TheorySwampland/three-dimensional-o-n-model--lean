module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An arbitrary lattice input together with tables in separate boxes. Only
the prediction of the input at its own wall and the prices of the tables
enter the bound of the expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Planar.Stress (position)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Planar.Stress.Fixed.Construction (WallGate.heatedPinning boxWord)
open Planar.Stress.Fixed.Gap.Compact (ApartAt)
open Collision (cell)
open Mobius Mobius.Table
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R₀ : ℝ}

/-- Lattice inputs in the boxes of a mesh with bounded predictions. -/
structure Input (m : Mesh ν F p Q R₀) (X : ℕ → Observable) (A : ℝ) : Prop where
  finite : ∀ᶠ i in atTop, IsBoundedObservable (X i)
  inside : ∀ᶠ i in atTop, DependsOn (X i) (box (m.radius i) : Set Site)
  price : ∀ᶠ i in atTop, prediction (X i) (m.radius i) ≤ A

/-- The expectation of an input times a table. -/
def sampled (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν F p Q R₀) (X : ℕ → Observable) (T : Table)
    (i : ℕ) : ℝ := ∫ σ, X i σ * m.read hν T i σ ∂ν.toMeasure

theorem input_bound (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {R₀ : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable}
      {A : ℝ}, Q ∈ clusterLaws ν F p → 0 < R₀ → 0 ≤ A → Input m X A →
      ∀ {n : ℕ} (v : Fin n → Point 2) (ρ M : Fin n → ℝ) (T : Fin n → Table),
        (∀ i, 0 < ρ i) → (∀ i, T i ∈ Clean (ball 0 (ρ i))) →
        (∀ i j, i ≠ j → 10*(ρ i + ρ j) < dist (v i) (v j)) → (∀ i, 10*(R₀ + ρ i) < ‖v i‖) →
        (∀ i, Priced hν F p Q (T i) (ρ i) (M i)) → ∀ ε > (0:ℝ), ∀ᶠ k in atTop,
          |sampled hν m X (∏ i, place (v i) (T i)) k| ≤ C^(n+2) * (A * ∏ i, M i) + ε := by
  obtain ⟨C,hC,hc⟩ := WallGate.heatedPinning Current.bounded_twist
  refine ⟨C,hC,?_⟩
  intro F p Q R₀ m X A hQ hR₀ hA hX n v ρ M T hρ hT hv hv₀ h ε hε
  let μ (i : Fin n) : Mesh ν F p Q (ρ i) := m.shift (v i) (ρ i) (hρ i).le
  let B := 4*R₀ + ∑ i, (‖v i‖ + 4*ρ i) + 1
  have hterm (i : Fin n) : ‖v i‖ + 4*ρ i ≤ ∑ i, (‖v i‖ + 4*ρ i) :=
    Finset.single_le_sum (f := fun i => ‖v i‖ + 4*ρ i)
      (fun i _ => add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (hρ i).le)) (Finset.mem_univ i)
  have hsum : 0 ≤ ∑ i, (‖v i‖ + 4*ρ i) :=
    Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (hρ i).le)
  have hB : 0 < B := by unfold B; linarith only [hR₀,hsum]
  let L : Mesh ν F p Q B := m.shift 0 B hB.le
  let c (k : ℕ) : Fin (n+1) → Site := Fin.cons 0 fun i => cell (m.spacing k) (v i)
  let q (k : ℕ) : Fin (n+1) → ℕ := Fin.cons (m.radius k) fun i => (μ i).radius k
  let Y (k : ℕ) : Fin (n+1) → Observable := Fin.cons (X k) fun i => (μ i).read hν (T i) k
  have hM (i) : 0 ≤ M i := (h i).nonneg hQ (hρ i).le
  have hword (k : ℕ) (σ : SpinConfiguration 2) :
      X k σ * m.read hν (∏ i, place (v i) (T i)) k σ = boxWord (c k) (Y k) σ := by
    have hp : m.read hν (∏ i, place (v i) (T i)) k σ =
        ∏ i, m.read hν (place (v i) (T i)) k σ := map_prod (MvPolynomial.eval _) _ _
    rw [hp]
    unfold boxWord
    rw [Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ =>
      congrFun (read_shift hν m (v i) (hρ i).le (T i) k) σ)
    change X k σ = X k _
    refine congrArg (X k) (funext fun y => ?_)
    change σ y = σ (0 + y)
    rw [zero_add]
  have hcenter (i) : Tendsto (fun k => position (m.spacing k) (cell (m.spacing k) (v i))) atTop (𝓝 (v i)) :=
    tracks_cell m.vanishing _ _ (Set.mem_univ (v i))
  have hnorm (b : Spacing) (x : Site) : ‖position b x‖ = b.val * ‖x‖ := norm_sample_site b x
  have hsep : ∀ᶠ k in atTop, ApartAt (c k) (q k) := by
    have h₁ : ∀ᶠ k in atTop, ∀ i j : Fin n, i ≠ j →
        10*(((μ i).radius k : ℝ) + (μ j).radius k) < dist (cell (m.spacing k) (v i)) (cell (m.spacing k) (v j)) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact .of_forall fun _ hne => (hne hij).elim
      have h₂ := (((μ i).scale.add (μ j).scale).const_mul 10).eventually_lt
        ((hcenter i).sub (hcenter j)).norm ((dist_eq_norm (v i) (v j)) ▸ hv i j hij)
      filter_upwards [h₂] with k hk _
      rw [← position_sub,hnorm] at hk
      rw [dist_eq_norm]
      refine (mul_lt_mul_iff_right₀ (m.spacing k).property).mp (lt_of_eq_of_lt ?_ hk)
      change _ = 10 * ((m.spacing k).val * _ + (m.spacing k).val * _)
      ring
    have h₃ : ∀ᶠ k in atTop, ∀ i : Fin n,
        10*((m.radius k : ℝ) + (μ i).radius k) < ‖cell (m.spacing k) (v i)‖ := by
      refine eventually_all.mpr fun i => ?_
      have h₂ := ((m.scale.add (μ i).scale).const_mul 10).eventually_lt (hcenter i).norm (hv₀ i)
      filter_upwards [h₂] with k hk
      rw [hnorm] at hk
      refine (mul_lt_mul_iff_right₀ (m.spacing k).property).mp (lt_of_eq_of_lt ?_ hk)
      change _ = 10 * ((m.spacing k).val * _ + (m.spacing k).val * _)
      ring
    filter_upwards [h₁,h₃] with k hk hk' i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j =>
        change 10*((m.radius k : ℝ) + (μ j).radius k) < dist (0 : Site) _
        rw [dist_zero_left]
        exact hk' j
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change 10*(((μ i).radius k : ℝ) + m.radius k) < dist _ (0 : Site)
        rw [dist_zero_right,add_comm]
        exact hk' i
      | succ j => exact hk i j fun he => hij (congrArg Fin.succ he)
  have hfit : ∀ᶠ k in atTop, ∀ i, StatisticalMechanics.move (c k i) (box (4 * q k i)) ⊆ box (L.radius k - 1) := by
    have hreach {u : ℕ → Site} {r : ℕ → ℕ} {x : Point 2} {s : ℝ}
        (hu : Tendsto (fun k => position (m.spacing k) (u k)) atTop (𝓝 x))
        (hr : Tendsto (fun k => (m.spacing k).val * (r k : ℝ)) atTop (𝓝 s)) (hs : ‖x‖ + 4*s < B) :
        ∀ᶠ k in atTop, StatisticalMechanics.move (u k) (box (4 * r k)) ⊆ box (L.radius k - 1) := by
      have h₁ := (hu.norm.add (hr.const_mul 4)).add m.vanishing
      rw [add_zero] at h₁
      filter_upwards [h₁.eventually_lt L.scale hs] with k hk
      have hp := (m.spacing k).property
      rw [hnorm] at hk
      have hk' : ‖u k‖ + 4 * (r k : ℝ) + 1 < L.radius k := by
        refine (mul_lt_mul_iff_right₀ hp).mp (lt_of_eq_of_lt ?_ hk)
        ring
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      have hy' := mem_box_norm.mp hy
      rw [Nat.cast_mul,Nat.cast_ofNat] at hy'
      have hr' : 1 ≤ L.radius k := by
        have : (0:ℝ) < L.radius k := lt_of_le_of_lt (by positivity) hk'
        exact_mod_cast this
      apply mem_box_norm.mpr
      rw [Nat.cast_sub hr',Nat.cast_one]
      refine (norm_add_le (u k) y).trans ?_
      linarith only [hy',hk']
    refine eventually_all.mpr fun i => ?_
    cases i using Fin.cases with
    | zero =>
      refine hreach (u := fun _ => 0) (x := 0) ?_ m.scale (by rw [norm_zero]; unfold B; linarith only [hsum])
      have h₂ (k : ℕ) : position (m.spacing k) (0 : Site) = 0 := by
        rw [← norm_eq_zero,hnorm,norm_zero,mul_zero]
      simp only [h₂]
      exact tendsto_const_nhds
    | succ i => exact hreach (hcenter i) (μ i).scale (by unfold B; linarith only [hterm i,hR₀])
  have hcont : Tendsto (fun δ : ℝ => C^(n+2) * (A * ∏ i, (M i + δ))) (𝓝[>] 0) (𝓝 (C^(n+2) * (A * ∏ i, M i))) := by
    have hd : Continuous fun δ : ℝ => C^(n+2) * (A * ∏ i, (M i + δ)) := by fun_prop
    have := (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [add_zero] using this
  obtain ⟨δ,hδ,hδ'⟩ := ((hcont.eventually_le_const
    (show C^(n+2) * (A * ∏ i, M i) < C^(n+2) * (A * ∏ i, M i) + ε by linarith only [hε])).and
      self_mem_nhdsWithin).exists
  filter_upwards [eventually_all.mpr fun i => h i (μ i) δ hδ',
    eventually_all.mpr fun i => (μ i).inside (hν := hν) (hT i),
    eventually_all.mpr fun i => (μ i).positive (hρ i),m.positive hR₀,L.positive hB,hsep,hfit,
    hX.finite,hX.inside,hX.price] with k hk hin hr hr₀ hr' hs hf hfin hins hprice
  have hq (i) : 0 < q k i := by
    cases i using Fin.cases with
    | zero => exact hr₀
    | succ i => exact hr i
  have hbd (i) : IsBoundedObservable (Y k i) := by
    cases i using Fin.cases with
    | zero => exact hfin
    | succ i => exact sample_bounded _ _ _
  have hdep (i) : DependsOn (Y k i) (box (q k i) : Set Site) := by
    cases i using Fin.cases with
    | zero => exact hins
    | succ i => exact hin i
  have hpr := Planar.Stress.Fixed.Gap.Infinity.product_price hs hq hr' hf hC
    (fun i => (hc betaChi Threshold.betaChi_pos.le le_rfl _ (hq i)).1) hbd hdep
  have hloc : DependsOn (boxWord (c k) (Y k)) (box (L.radius k) : Set Site) := by
    intro σ τ he
    refine Finset.prod_congr rfl fun i _ => hdep i fun x hx => he (c k i + x) ?_
    exact Critical.Cut.box_subset (Nat.sub_le _ _) (hf i ((StatisticalMechanics.mem_move _ x).mpr
      (Critical.Cut.box_subset (by omega) hx)))
  have hwbd : IsBoundedObservable (boxWord (c k) (Y k)) :=
    Planar.Stress.Fixed.Construction.Transfer.group_bounded hbd (c k) Finset.univ
  have hmean := Thermal.Dose.Transport.mean_bound hν hr' hC
    (hc betaChi Threshold.betaChi_pos.le le_rfl _ hr').1 hwbd hloc
  unfold sampled
  rw [integral_congr_ae (.of_forall (hword k))]
  refine hmean.trans ((mul_le_mul_of_nonneg_left hpr hC.le).trans (le_trans ?_ hδ))
  rw [Fin.prod_univ_succ,← mul_assoc,← pow_succ']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul hprice (Finset.prod_le_prod₀ (fun i _ => prediction_nonneg _ _) fun i _ => hk i)
    (Finset.prod_nonneg fun i _ => prediction_nonneg _ _) hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
