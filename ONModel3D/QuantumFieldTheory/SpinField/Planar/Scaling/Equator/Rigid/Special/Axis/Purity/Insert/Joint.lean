module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Left
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A reading and a matrix contraction that act at the same time, on two sides
of a vertical plane, act together with norm at most a fixed multiple of the
prediction of the reading. The matrix may touch the vertical plane. The box
of the reading is sixteen radii away from it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (level lower upper)
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Stress.Fixed.Construction
open Recovery.Plane.Sheet.Mirror (reflection half)
open Recovery.Plane.Sheet.Mirror.Time (Bounded Tested bounded_memLp translate_side)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)
open scoped Topology ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

/-- Continuous approximation of a reading, with control of the prediction. -/
theorem read_approx (ν : ProbabilityMeasure Config) {W : Observable} {s : ℕ} (hs : 1 ≤ s)
    (hW : IsBoundedObservable W) (hd : DependsOn W (box s : Set Site)) :
    ∃ (R : ℝ) (g : ℕ → Observable) (e : ℕ → ℝ), (∀ l, Continuous (g l)) ∧
      (∀ l, DependsOn (g l) (box s : Set Site)) ∧ (∀ l σ, |g l σ| ≤ R) ∧
      (∀ᵐ σ ∂ν.toMeasure, Tendsto (fun l => g l σ) atTop (𝓝 (W σ))) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ l, prediction (g l) s ≤ prediction W s + e l := by
  obtain ⟨R,g,hg,hgd,hR,hlim,hfree⟩ := WallGate.approx ν (freeCube s) hW hd
  have hgb (l : ℕ) : IsBoundedObservable (g l) := .of_continuous (hg l)
  refine ⟨R,g,fun l => ∫ σ, |(g l - W) σ| ∂(freeCube s).toMeasure,hg,hgd,hR,hlim,?_,fun l => ?_⟩
  · obtain ⟨K,hK⟩ := hW.2
    have h₀ : (∫ _ : Config, (0:ℝ) ∂(freeCube s).toMeasure) = 0 := integral_zero _ _
    rw [← h₀]
    refine tendsto_integral_of_dominated_convergence (fun _ => R+K)
      (fun l => ((hg l).measurable.sub hW.1).abs.aestronglyMeasurable) (integrable_const _)
      (fun l => .of_forall fun σ => ?_) ?_
    · rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hR l σ) (hK σ))
    · filter_upwards [hfree] with σ hσ
      have := (hσ.sub_const (W σ)).abs
      rwa [sub_self,abs_zero] at this
  · have h₁ := Stress.Fixed.prediction_add_le hW ((hgb l).sub hW) s
    rw [add_sub_cancel] at h₁
    exact h₁.trans (add_le_add le_rfl (prediction_le_integral hs ((hgb l).sub hW).1
      (((hgb l).sub hW).integrable _)))

/-- The chain of readings between two copies of a function of the plane. -/
def readings (W : Observable) (a b k : ℕ) (v : Observable) (σ : Config) : ℝ :=
  v σ * (∏ i ∈ Finset.range (2*k), part W i (shift (lift (place a b i)) σ)) *
    v (shift (lift (2*k*(a+b))) σ)

variable {ν : ProbabilityMeasure Config} {s a b : ℕ}

theorem readings_limit (hν : IsFreeBoundaryState betaChi ν) {W v : Observable} {R : ℝ}
    {g : ℕ → Observable} (hg : ∀ l, Continuous (g l)) (hR : ∀ l σ, |g l σ| ≤ R)
    (hlim : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun l => g l σ) atTop (𝓝 (W σ)))
    (hv : Continuous v) {Φ : Config → ℂ} (hΦ : Measurable Φ) (bΦ : Bounded Φ) (k : ℕ) :
    Tendsto (fun l => ∫ σ, Φ σ * (readings (g l) a b k v σ : ℂ) ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, Φ σ * (readings W a b k v σ : ℂ) ∂ν.toMeasure)) := by
  obtain ⟨K,hK⟩ := (IsBoundedObservable.of_continuous hv).2
  obtain ⟨L,hL⟩ := bΦ
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK (Stress.Fixed.exterior 0))
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL (Stress.Fixed.exterior 0))
  have hR₀ : 0 ≤ R := (abs_nonneg _).trans (hR 0 (Stress.Fixed.exterior 0))
  have hpart (l i : ℕ) (σ : Config) : |part (g l) i σ| ≤ R := by
    unfold part piece
    split
    · exact hR l _
    · exact hR l σ
  have hc (l : ℕ) : Continuous (readings (g l) a b k v) :=
    (hv.mul (continuous_finsetProd _ fun i _ => (part_continuous (hg l) i).comp
      (continuous_shift _))).mul (hv.comp (continuous_shift _))
  refine tendsto_integral_of_dominated_convergence (fun _ => L * (K * R^(2*k) * K))
    (fun l => (hΦ.mul (Complex.measurable_ofReal.comp (hc l).measurable)).aestronglyMeasurable)
    (integrable_const _) (fun l => .of_forall fun σ => ?_) ?_
  · rw [norm_mul,Complex.norm_real,readings,norm_mul,norm_mul,norm_prod]
    refine mul_le_mul (hL σ) (mul_le_mul (mul_le_mul (hK σ) ?_ (by positivity) hK₀) (hK _)
      (norm_nonneg _) (by positivity)) (by positivity) hL₀
    calc
      _ ≤ ∏ _i ∈ Finset.range (2*k), R := by
        gcongr with i
        exact hpart l i _
      _ = _ := by rw [Finset.prod_const,Finset.card_range]
  · have hflip : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun l => flip (g l) σ) atTop (𝓝 (flip W σ)) :=
      (Scaling.Collision.Replica.Reflect.flip_preserving hν 0 0).quasiMeasurePreserving.ae hlim
    have hall : ∀ᵐ σ ∂ν.toMeasure, ∀ i : ℕ, Tendsto
        (fun l => part (g l) i (shift (lift (place a b i)) σ)) atTop
          (𝓝 (part W i (shift (lift (place a b i)) σ))) := by
      refine ae_all_iff.mpr fun i => ?_
      have hs := Scaling.Thermal.Bond.shift_preserves hν (lift (place a b i))
      have hp : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun l => part (g l) i σ) atTop (𝓝 (part W i σ)) := by
        unfold part piece
        split
        · exact hflip
        · exact hlim
      exact hs.quasiMeasurePreserving.ae hp
    filter_upwards [hall] with σ hσ
    exact ((Complex.continuous_ofReal.tendsto _).comp (((tendsto_finsetProd _ fun i _ =>
      hσ i).const_mul _).mul_const _)).const_mul _

variable {hν : IsFreeBoundaryState betaChi ν} {j : Fin 3} {m : ℤ} {side : Bool}
    {T T' : Whole ν →L[ℂ] Whole ν}

/-- The alternating chain of matrices with bounded ends. -/
def matrices (z' : Tested hν side j m T') (z : Tested hν side j m T) (a b k : ℕ) (v : Observable)
    (σ : Config) : ℂ :=
  (v σ : ℂ) * word z'.value z.value a b k σ * (v (shift (lift (2*k*(a+b))) σ) : ℂ)

/-- Readings on one side and matrices on the other side of the plane. -/
theorem side_bound (hj : j ≠ 0) (z' : Tested hν side j m T') (z : Tested hν side j m T)
    {C : ℝ} (hC : ∀ (L : Type) [Fintype L] (s : ℕ), 1 ≤ s →
      ∀ (x : L → Site) (Z : L → Observable) (H : Observable) (K : ℝ),
        (Pairwise fun i j => 32 * (s : ℝ) ≤ ‖x i - x j‖) →
        (∀ i, Continuous (Z i)) → (∀ i, DependsOn (Z i) (box s : Set Site)) →
        (∀ i, WallGate.Door.Far s (x i) H) → Continuous H → (∀ σ, |H σ| ≤ K) →
        |∫ σ, (∏ i, Z i (shift (x i) σ)) * H σ ∂ν.toMeasure| ≤ K * ∏ i, C * prediction (Z i) s)
    (hs : 1 ≤ s) (ha : 16*s ≤ a) (hb : 16*s ≤ b) (hm : 16*(s:ℤ) ≤ if side then m else -m)
    {W : Observable} (hW : Continuous W) (hd : DependsOn W (box s : Set Site)) (F : Factors)
    {K L : ℝ} (hK : ∀ σ, |F.on (· ∈ half (!side) j m) σ| ≤ K)
    (hL : ∀ σ, |F.on (· ∉ half (!side) j m) σ| ≤ L) (k : ℕ) :
    ‖∫ σ, matrices z' z a b k (F.on (· ∉ half (!side) j m)) σ *
      (readings W a b k (F.on (· ∈ half (!side) j m)) σ : ℂ) ∂ν.toMeasure‖ ≤
        (L*K)^2 * ((C * prediction W s)^2)^k := by
  let v := F.on (· ∈ half (!side) j m)
  let u := F.on (· ∉ half (!side) j m)
  have hv : Continuous v := F.on_continuous _
  have hu : Continuous u := F.on_continuous _
  have hoff (w : Site) (hw : w ∉ half (!side) j m) : w ∈ half side j m := by
    cases side
    · have h : ¬ m ≤ w j := hw
      exact (not_le.mp h).le
    · have h : ¬ w j ≤ m := hw
      exact (not_le.mp h).le
  have hup (n : ℕ) (w : Site) (b : Bool) : lift n + w ∈ half b j m ↔ w ∈ half b j m := by
    have : (lift n + w) j = w j := by simp [lift,hj]
    cases b
    · change (lift n + w) j ≤ m ↔ w j ≤ m
      rw [this]
    · change m ≤ (lift n + w) j ↔ m ≤ w j
      rw [this]
  have hbox (w : Site) (hw : w ∈ box s) : w ∈ half (!side) j m := by
    have h := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hw j
    cases side
    · change m ≤ w j
      simp only [Bool.false_eq_true,ite_false] at hm
      omega
    · change w j ≤ m
      simp only [ite_true] at hm
      omega
  have hsize : 16*(s:ℤ) ≤ |m| := by
    cases side
    · simp only [Bool.false_eq_true,ite_false] at hm
      exact hm.trans (neg_le_abs m)
    · simp only [ite_true] at hm
      exact hm.trans (le_abs_self m)
  let Φ := matrices z' z a b k u
  let Ψ (σ : Config) : ℂ := (readings W a b k v σ : ℂ)
  have hz (i : ℕ) : Measurable[observed 2 (half side j m)] (piece z'.value z.value i) := by
    unfold piece
    split
    · exact z'.side
    · exact z.side
  have hzb (i : ℕ) : Bounded (piece z'.value z.value i) := by
    unfold piece
    split
    · exact z'.bounded
    · exact z.bounded
  have hwm : Measurable (word z'.value z.value a b k) := by
    unfold word
    exact Finset.measurable_fun_prod _ fun i _ =>
      ((hz i).mono (observed_le 2 _) le_rfl).comp (continuous_shift _).measurable
  have hwb : Bounded (word z'.value z.value a b k) := by
    choose B hB using hzb
    refine ⟨∏ i ∈ Finset.range (2*k), B i,fun σ => ?_⟩
    rw [word,norm_prod]
    gcongr with i
    exact hB i _
  have hΦm : Measurable Φ := ((Complex.measurable_ofReal.comp hu.measurable).mul hwm).mul
    (Complex.measurable_ofReal.comp (hu.comp (continuous_shift _)).measurable)
  have hΦb : Bounded Φ := ((Factors.complex_bounded hu).mul hwb).mul
    ((Factors.complex_bounded hu).comp _)
  have hΨc : Continuous (readings W a b k v) :=
    (hv.mul (continuous_finsetProd _ fun i _ => (part_continuous hW i).comp
      (continuous_shift _))).mul (hv.comp (continuous_shift _))
  have hΦd : DependsOn Φ (half side j m) := by
    intro σ τ he
    have h₁ : u σ = u τ := F.on_depends _ fun w hw => he w (hoff w hw.2)
    have h₂ : u (shift (lift (2*k*(a+b))) σ) = u (shift (lift (2*k*(a+b))) τ) :=
      F.on_depends _ fun w hw => he _ ((hup _ w side).mpr (hoff w hw.2))
    have h₃ : word z'.value z.value a b k σ = word z'.value z.value a b k τ :=
      Finset.prod_congr rfl fun i _ => dependsOn_of_observed (hz i) fun w hw =>
        he _ ((hup _ w side).mpr hw)
    simp only [Φ,matrices,h₁,h₂,h₃]
  have hΨd : DependsOn Ψ (half (!side) j m) := by
    intro σ τ he
    have h₁ : v σ = v τ := F.on_depends _ fun w hw => he w hw.2
    have h₂ : v (shift (lift (2*k*(a+b))) σ) = v (shift (lift (2*k*(a+b))) τ) :=
      F.on_depends _ fun w hw => he _ ((hup _ w (!side)).mpr hw.2)
    have h₃ : (∏ i ∈ Finset.range (2*k), part W i (shift (lift (place a b i)) σ)) =
        ∏ i ∈ Finset.range (2*k), part W i (shift (lift (place a b i)) τ) :=
      Finset.prod_congr rfl fun i _ => part_depends hd i fun w hw =>
        he _ ((hup _ w (!side)).mpr (hbox w hw))
    simp only [Ψ,readings,h₁,h₂,h₃]
  have hΨm : Measurable Ψ := Complex.measurable_ofReal.comp hΨc.measurable
  have hΨb : Bounded Ψ := Factors.complex_bounded hΨc
  have h := cauchy_both hν (b := side) (j := j) (m := m) (F := Φ) (Z := Ψ) (bounded_memLp ν hΦm hΦb)
    (bounded_memLp ν hΨm hΨb) (measurable_observed hΦm hΦd) (measurable_observed hΨm hΨd)
  have h₁ := right_bound (a := a) (b := b) hj z' z (by omega) (by omega)
    (v := fun σ => (u σ : ℂ)) (Complex.measurable_ofReal.comp hu.measurable)
    (fun σ τ he => congrArg Complex.ofReal (F.on_depends _ fun w hw => he w hw.1)) (K := L)
    (fun σ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hL σ) k
  have h₂ := left_bound hC hs ha hb hj hsize hW hd (fun w hw => F.support_plane hw) hv
    (F.on_support _) hK k
  have h₃ : (∫ σ, Ψ σ * conj (Ψ (reflection j m σ)) ∂ν.toMeasure) =
      ((∫ σ, readings W a b k v σ * readings W a b k v (reflection j m σ) ∂ν.toMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Ψ,Complex.conj_ofReal,Complex.ofReal_mul]
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK (Stress.Fixed.exterior 0))
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL (Stress.Fixed.exterior 0))
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h.trans ?_)
  rw [h₃,Complex.norm_real]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
