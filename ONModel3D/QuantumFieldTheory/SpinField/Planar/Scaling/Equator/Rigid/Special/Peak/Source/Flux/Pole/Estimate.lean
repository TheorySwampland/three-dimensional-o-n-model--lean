module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Work
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The polar bound survives the nested limit of the table and
the grid. The only covariance needed is the limit for one entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_finsetSum_le prediction_smul)
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Stress.Fixed.Gap (pairing)
open WallFilter.Average (act)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Thermal.Exclusion.Delete.Exterior.Motion (WallCost)
open Metric
open scoped ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    (K : Column g) {d C A v B L e η : ℝ} {x : Point 2}

theorem weight_bound : ∃ L > (0:ℝ), ∀ x ∈ region 1 1, ∀ k i j, |weight x k i j| ≤ L := by
  have hd : ContDiff ℝ ∞ ⇑Selection.Network.Eliminate.Origin.Cap.Traction.Flux.disc :=
    Selection.Network.Eliminate.Origin.Cap.Traction.Flux.disc.contDiff
  have hc : Continuous weight := by
    refine continuous_pi fun k => continuous_pi fun i => continuous_pi fun j => ?_
    exact ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      ((continuous_apply j).comp (Stress.WardFlux.special_smooth k).continuous)
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : Point 2) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 L,lt_max_of_lt_left one_pos,fun x hx k i j => ?_⟩
  have hm : x ∈ closedBall 0 2 := by
    rw [mem_closedBall,dist_zero_right]
    simpa only [mul_one] using hx.2
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans
    ((hL x hm).trans (le_max_right _ _))))

def send (X : Box u g.a) (d : ℝ) (x : Point 2) (e : ℝ) (n : ℕ) (k : Fin 3) :=
  contract (weight x k) (fun i j => X.placed n * probe K (d • x) e i j n)

def basis (K : Column g) (C A L : ℝ) : ℝ := 9*L*(C^2*A*2*K.M*64^6)

theorem send_cost (hc : WallCost C) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A)
    (X : Box u g.a) (hx : X.point = 0) (hs : X.size = d/64) (hb : X.bound = A/(d/64)^3)
    (hu : x ∈ region 1 1) (hw : ∀ k i j, |weight x k i j| ≤ L)
    (he : 0 < e) (he' : 2*e < d/64) :
    Cost u t (4*d) (basis K C A L / d^6) (send K X d x e) := by
  have hM := K.templates.size.2.2.1
  have hl : d ≤ ‖d • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg hd.le]
    exact le_mul_of_one_le_right hd.le hu.1
  have ht : ‖d • x‖ ≤ 2*d := by
    rw [norm_smul,Real.norm_of_nonneg hd.le,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by simpa using hu.2) hd.le
  intro k
  rw [basis,mul_div_assoc]
  exact contract_price (hw k) (by positivity)
    (probe_cost K hc hC hd X hx hs hb hl ht he he')

def Entries (X Y : Box u g.a) (T : Point 2 → Stress.Tensor) (y : Point 2) : Prop :=
  ∀ (ρ : CubeAction) (i j : Fin 3), Tendsto (fun p : ℝ × ℕ =>
    pairing ν (act ρ (probe K y p.1 (ρ.1 i) (ρ.1 j) p.2)) ((X.placed * Y.placed) p.2))
      ((𝓝[>] 0).curry (u : Filter ℕ))
      (𝓝 (sign ρ i * sign ρ j * T (frame ρ y) i j))

theorem send_limit (X Y : Box u g.a) (T : Point 2 → Stress.Tensor)
    (hx : ∀ᶠ i in u, WallFilter.Scalar (X.placed i)) (he : Entries K X Y T (d • x))
    (k : Fin 3) : Tendsto (fun p : ℝ × ℕ => mean (fun ρ => sign ρ k *
      pairing ν (act ρ (send K X d x p.1 p.2 (ρ.1 k))) (Y.placed p.2)))
      ((𝓝[>] 0).curry (u : Filter ℕ)) (𝓝 (mean (fun ρ => component ρ T d k x))) := by
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun ρ _ => Tendsto.const_mul _ ?_)
  refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (he ρ i j).const_mul (weight x (ρ.1 k) (ρ.1 i) (ρ.1 j))).congr' ?_
  refine eventually_curry_iff.mpr (.of_forall fun e => ?_)
  filter_upwards [X.bounded,hx,Y.bounded] with n h₁ h₂ h₃
  exact (contract_pair ρ (weight x (ρ.1 k)) (Z := fun i j => probe K (d • x) e i j n)
    h₁ h₂ h₃ fun _ _ => g.bounded _ _ _).symm

theorem estimate (hc : WallCost C) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A)
    (X Y : Box u g.a) (hx : X.point = 0) (hs : X.size = d/64) (hb : X.bound = A/(d/64)^3)
    (hu : x ∈ region 1 1) (hw : ∀ k i j, |weight x k i j| ≤ L)
    (hf : ∀ᶠ i in u, WallFilter.Scalar (X.placed i)) (hY : Guard u t ν Y.placed v B η)
    (hv : 8*d ≤ v) (T : Point 2 → Stress.Tensor) (he : Entries K X Y T (d • x))
    (k : Fin 3) : |mean (fun σ => component σ T d k x)| ≤
      B * (4*d)^(2+η) * (basis K C A L / d^6) := by
  have : ((𝓝[>] (0:ℝ)).curry (u : Filter ℕ)).NeBot := by
    constructor
    intro hc'
    have hu' : ∀ᶠ _ in (𝓝[>] (0:ℝ)).curry (u : Filter ℕ), False := by simp [hc']
    exact (eventually_curry_iff.mp hu').exists.choose_spec.exists.choose_spec
  refine le_of_tendsto (send_limit K X Y T hf he k).abs (eventually_curry_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < d/128)] with e h
  exact hY _ (by positivity) (by linarith) _ _
    (send_cost K hc hC hd hA X hx hs hb hu hw h.1 (by linarith [h.2])) k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
