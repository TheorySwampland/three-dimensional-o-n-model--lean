module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! # Transporting the projected word to the exterior shell -/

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

open Construction.Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {X : ℕ → Observable} {q C U R d : ℝ} {k : ℕ}

def Remote (n : ℕ → ℕ) (X : ℕ → Observable) (d q U : ℝ) : Prop :=
  ∀ᶠ j in atTop, IsBoundedObservable (X j) ∧ DependsOn (X j) (box ⌊d*n j⌋₊ : Set Site) ∧
    prediction (X j) ⌊d*n j⌋₊ ≤ U * d ^ (-q)

theorem scale_step (hn : Tendsto n atTop atTop) (hR : 0 < R) (hd : 0 < d)
    (hk : k * R < d) :
    ∀ᶠ j in atTop, k * ⌊R * n j⌋₊ ≤ ⌊d * n j⌋₊ ∧
      (⌊R * n j⌋₊ : ℝ) / ⌊d * n j⌋₊ ≤ (2*R) / d := by
  have hu := PointSource.fraction_limit hn hR
  have hv := PointSource.fraction_limit hn hd
  have hl := (hu.const_mul (k:ℝ)).eventually_lt hv hk
  have hr := (hu.div hv hd.ne').eventually_le_const (show R/d < (2*R)/d from
    (div_lt_div_iff_of_pos_right hd).mpr (by linarith))
  filter_upwards [hl,hr] with j hj hj'
  constructor
  · have hh := (mul_lt_mul_iff_right₀ (mesh (n j)).property).mp
      ((mul_left_comm _ (k:ℝ) _).trans_lt hj)
    exact_mod_cast hh.le
  simp only [Pi.div_apply] at hj'
  rw [mul_div_mul_left _ _ (mesh (n j)).property.ne'] at hj'
  exact hj'

/-- The polar character kills the mean. Internal averaging then puts the
projected observable in the class covered by the strict prediction gain. -/
theorem remote (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (hq : 1 < q) (hC : 0 < C) (hk : 0 < k)
    (hg : Gain ν q C k) (hp : Priced n X) (a : Fin 3) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d in atTop,
      Remote n (fun j => internalAverage (polar a (X j))) d q A := by
  obtain ⟨R,U,hR,hU,hu⟩ := hp
  let A := C * (2*R)^q * ((Fintype.card Signs : ℝ) * U)
  refine ⟨A, by unfold A; positivity, ?_⟩
  filter_upwards [eventually_gt_atTop ((k:ℝ)*R),eventually_gt_atTop (0:ℝ)] with d hk' hd
  have ht := fraction_grows hn hR
  filter_upwards [hu, ht.eventually hg, ht.eventually_gt_atTop 0,scale_step hn hR hd hk']
    with j hj hg' hr hratio
  obtain ⟨hb,hs,hb'⟩ := hj
  let Y := polar a (X j)
  have hv : IsBoundedObservable Y := polar_bounded a hb
  have hy : DependsOn Y (box ⌊R*n j⌋₊ : Set Site) := polar_support a hs
  have hi := (show IsCylinderProbe Y from ⟨hv,_,hy⟩).internalAverage.orthogonal
  have hz := (mean_average hν hv).trans (polar_centered (Threshold.reflected hν).1.cubic a hb)
  have hY := internalAverage_dependsOn hy
  refine ⟨hv.internalAverage,
    dependsOn_box_mono ((Nat.le_mul_of_pos_left _ hk).trans hratio.1) hY,
    (hg' _ hv.internalAverage hY hi hz _ hratio.1).trans ?_⟩
  have hq' : 0 ≤ q := by linarith
  have hf := Real.rpow_le_rpow (by positivity) hratio.2 hq'
  have hm := (average_price a hb hr hs).trans
    (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hf hC.le) hm (prediction_nonneg ..)
    (by positivity)).trans_eq ?_
  rw [Real.div_rpow (by positivity) hd.le,Real.rpow_neg hd.le]
  unfold A
  ring

end

section

open Visitor
open QFTInfra.LatticeMaximalCorrelation (shift)
open Shell.Visitor (physical)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C U E q r d : ℝ}
    {n : ℕ → ℕ} {X Y : Observable} {v : Site} {L : ℕ}

theorem two_box (hc : Compact.ProductControl ν C) (hL : 2 ≤ L)
    (hv : 10 * ((L:ℝ) + L) < ‖v‖)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hx : DependsOn X (box L : Set Site)) (hy : DependsOn Y (box L : Set Site))
    (hU : prediction X L ≤ U) (hE : prediction Y L ≤ E) :
    |pairing ν X (shift v Y)| ≤ C^2 * (U * E) := by
  have ha : Compact.ApartAt ![(0:Site),v] (fun _ => L) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change 10 * ((L:ℝ) + L) < dist 0 v
      rwa [dist_zero_left]
    · change 10 * ((L:ℝ) + L) < dist v 0
      rwa [dist_zero_right]
    · exact (hij rfl).elim
  have hb : ∀ i, IsBoundedObservable (![X,Y] i) := by
    intro i
    fin_cases i
    · exact hX
    · exact hY
  have hs : ∀ i, DependsOn (![X,Y] i) (box L : Set Site) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have he : Transfer.productWord ν ![X,Y] ![0,v] = pairing ν X (shift v Y) := by
    have ht (σ : SpinConfiguration 2) : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by
      funext x
      simp [QFTInfra.LatticeMaximalCorrelation.translate]
    simp only [Transfer.productWord, Fin.prod_univ_two, Matrix.cons_val_zero,Matrix.cons_val_one,ht]
    rfl
  have hh := hc (fun _ => hL) ha hb hs
  rw [he,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hU hE (prediction_nonneg ..) ((prediction_nonneg ..).trans hU)) (sq_nonneg _))

theorem shell_gap (hn : Tendsto n atTop atTop) (hr : 0 < r)
    {u : Point 2} (hu : u ∈ unitShell) :
    ∀ᶠ j in atTop, 10 * ((⌊(r/64)*n j⌋₊ : ℝ) + ⌊(r/64)*n j⌋₊) <
      ‖meshSite (n j - 1) (r • u)‖ := by
  have hd : 0 < r / 64 := by positivity
  have hq := PointSource.fraction_limit hn hd
  have hu' : r ≤ 2 * ‖r • u‖ :=
    calc
      _ ≤ radius (r • u) := by
        rw [Geometry.radius_smul hr.le]
        exact le_mul_of_one_le_right hr.le hu.1
      _ ≤ _ := Collision.Ring.radius_le_two_norm _
  have hx : Tendsto (fun j => position (mesh (n j)) (meshSite (n j - 1) (r • u)))
      atTop (𝓝 (r • u)) :=
    ((tendsto_meshSite (r • u)).comp (tendsto_sub_atTop_nat 1)).comp hn
  filter_upwards [((hq.add hq).const_mul 10).eventually_lt hx.norm (by linarith)] with j hj
  apply (mul_lt_mul_iff_right₀ (mesh (n j)).property).mp
  rw [mul_left_comm _ 10, mul_add,← site_norm]
  exact hj

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
