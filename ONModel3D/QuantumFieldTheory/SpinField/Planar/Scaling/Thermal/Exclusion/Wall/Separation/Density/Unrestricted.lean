module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Exhaustion
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! At a single spacing only finitely many terminal translations
will be tested. A single local approximation works for all of them
and for the value at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open scoped Topology
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState shift)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Y : ι → Observable} {C : ℝ} {i k : Fin 3} {a b : ι → ℤ} {q : ℕ}

variable {d e : ι → ℤ} {A W : ι → Observable}

/-- Both translations are measured relative to the fixed intervening slab. -/
def moved (ν : ProbabilityMeasure (SpinConfiguration 2)) (k : Fin 3)
    (X A Y W : Observable) (s t : ℕ) : ℝ :=
  raw ν (push k s X) (A * push k t (Y * W))

private theorem moved_limit (hr : IsReflectionPositiveState ν.toMeasure)
    {X A Y W : Observable} {V : ℕ → Observable}
    (hx : IsBoundedObservable X) (ha : IsBoundedObservable A) (hy : IsBoundedObservable Y)
    (hV : ∀ m, IsBoundedObservable (V m) ∧ ∀ σ, |V m σ| ≤ 1)
    (h : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun m => V m σ) atTop (𝓝 (W σ)))
    (k : Fin 3) (s t : ℕ) :
    Tendsto (fun m => moved ν k X A Y (V m) s t) atTop (𝓝 (moved ν k X A Y W s t)) := by
  let u := (Pi.single k (s : ℤ) : Site)
  let v := (Pi.single k (t : ℤ) : Site)
  let τ : SpinConfiguration 2 → SpinConfiguration 2 := QFTInfra.LatticeMaximalCorrelation.translate v
  have h₀ := bounded_shift hx u
  have h₁ := bounded_shift hy v
  let B := shift u X * (A * shift v Y)
  have hb : Integrable B ν.toMeasure := (h₀.mul (ha.mul h₁)).integrable _
  unfold moved raw
  refine tendsto_integral_of_dominated_convergence (fun σ => ‖B σ‖)
    (fun m => (h₀.mul (ha.mul (bounded_shift (hy.mul (hV m).1) v))).1.aestronglyMeasurable)
    hb.norm (fun m => ?_) ?_
  · refine .of_forall fun σ => ?_
    change ‖shift u X σ * (A σ * (Y (τ σ) * V m (τ σ)))‖ ≤ ‖B σ‖
    rw [← mul_assoc (A σ),← mul_assoc,norm_mul,Real.norm_eq_abs (V m _)]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hV m).2 _)
  · filter_upwards [(hr.stationary v).quasiMeasurePreserving.ae h] with σ hσ
    exact (hσ.const_mul (Y (τ σ))).const_mul (A σ) |>.const_mul (shift u X σ)

private theorem approximate_table (hr : IsReflectionPositiveState ν.toMeasure)
    {X A Y W : Observable} {D : Set Site}
    (hx : IsBoundedObservable X) (ha : IsBoundedObservable A) (hy : IsBoundedObservable Y)
    (hw : Tested D W) (k : Fin 3) (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ V : Observable, (Local D V ∧ ∀ σ, |V σ| ≤ 1) ∧
      ∀ s ≤ r, ∀ t ≤ r, |moved ν k X A Y V s t - moved ν k X A Y W s t| < ε := by
  obtain ⟨F,hF,hv⟩ := hw.approx ν
  have ht : ∀ᶠ m in atTop, ∀ s ≤ r, ∀ t ≤ r,
      |moved ν k X A Y (F m) s t - moved ν k X A Y W s t| < ε := by
    refine (eventually_all_finite (Set.finite_le_nat r)).mpr fun s _ => ?_
    refine (eventually_all_finite (Set.finite_le_nat r)).mpr fun t _ => ?_
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp
      (moved_limit hr hx ha hy (fun m => ⟨(hF m).1.1,(hF m).2⟩) hv k s t) ε he
  obtain ⟨m,hm⟩ := ht.exists
  exact ⟨F m,hF m,hm⟩

private theorem select {P : ι → Observable → Prop}
    (h : ∀ᶠ i in l, ∃ W, P i W) : ∃ V : ι → Observable, ∀ᶠ i in l, P i (V i) := by
  classical
  refine ⟨fun i => if hi : ∃ W, P i W then hi.choose else 0,?_⟩
  filter_upwards [h] with i hi
  simpa only [dite_eq_left hi] using hi.choose_spec

theorem unrestricted (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hn : Tendsto n l atTop) (hC : 0 < C)
    (hg : ∀ᶠ j in l, Gaps ν i (a j) (b j) (d j) (e j) (n j) C (X j) (Y j))
    (hp : ∀ᶠ j in l, Panel i (b j) (d j) (A j))
    (hw : ∀ᶠ j in l, Tested (upper i (e j)) (W j))
    (h : ∀ s t, Far l n q s → Far l n q t →
      Tendsto (fun j => moved ν k (X j) (A j) (Y j) (W j) (s j) (t j)) l (𝓝 0)) :
    Tendsto (fun j => raw ν (X j) (A j * (Y j * W j))) l (𝓝 0) := by
  let r (j : ι) := q*n j + 4*n j
  let f (Z : ι → Observable) (s t : ι → ℕ) (j : ι) :=
    moved ν k (X j) (A j) (Y j) (Z j) (s j) (t j)
  have he : ∀ᶠ j in l, ∃ V : Observable,
      (Local (upper i (e j)) V ∧ ∀ σ, |V σ| ≤ 1) ∧ ∀ s ≤ r j, ∀ t ≤ r j,
        |moved ν k (X j) (A j) (Y j) V s t - moved ν k (X j) (A j) (Y j) (W j) s t|
          < 1 / ((n j : ℝ) + 1) := by
    filter_upwards [hg,hp,hw] with j hj hb hw'
    exact approximate_table hr hj.hx.1 hb.1.1 hj.hy.1 hw' k (r j) (by positivity)
  obtain ⟨V,hV⟩ := select he
  have hz (s t : ι → ℕ) (hs : ∀ᶠ j in l, s j ≤ r j) (ht : ∀ᶠ j in l, t j ≤ r j) :
      Tendsto (f V s t - f W s t) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn)
    filter_upwards [hV,hs,ht] with j hj hsj htj
    rw [Real.norm_eq_abs]
    exact (hj.2 _ hsj _ htj).le
  have h₁ := plate_zero (q := q) hr hik hn hC hg hp (hV.mono fun _ hj => hj.1)
    (fun s t hs ht => by
      have ha := (hz s t (hs.mono fun _ he => he.2) (ht.mono fun _ he => he.2)).add
        (show Tendsto (f W s t) l (𝓝 0) from h s t hs ht)
      simpa only [Pi.sub_apply,sub_add_cancel,zero_add,f,moved] using ha)
  have h₂ : Tendsto (f V 0 0) l (𝓝 0) := by
    simpa only [f,moved,Pi.zero_apply,push_zero] using h₁
  have h₃ := h₂.sub (hz 0 0 (.of_forall fun _ => Nat.zero_le _)
    (.of_forall fun _ => Nat.zero_le _))
  simp only [Pi.sub_apply,sub_sub_cancel,sub_zero] at h₃
  simpa only [f,moved,Pi.zero_apply,push_zero] using h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
