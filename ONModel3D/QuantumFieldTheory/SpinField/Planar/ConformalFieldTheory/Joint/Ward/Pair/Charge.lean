module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Pair.Limit

/-! # Convergence of the charge of the pairs

The tested stress tensor stays at a positive distance from the replaced
label. The charge density of the pairs therefore converges uniformly,
with the integrable weight given by the gradient of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

open Conserved (cons_swap cons_rotor swap_head rotate_head rotor)

variable {G : Mixed} {ι : Type} [Fintype ι] {n : ℕ} {x : Config 2 (n+1)} {m : Label}
  {Δ Bj Bt : ℝ} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {D : Pairs ι}
  {f : Point 2 → ℝ} {c : Fin (n+1) → ℝ}

namespace Pairs

private theorem center_injective {y : Point 2}
    (hy : Function.Injective (Fin.cons y x : Config 2 (n+2))) :
    Function.Injective (Fin.cons (x 0) (Fin.cons y (Fin.tail x)) : Config 2 (n+2)) := by
  rw [← Fin.cons_self_tail x] at hy
  rw [← cons_swap y (x 0) (Fin.tail x)]
  exact hy.comp (Equiv.injective _)

theorem charge_center (hs : IsSplit Δ Bj Bt P Q G) (m : Label) (g : Generator 2)
    (l : Fin n → Label) (hx : Function.Injective x) (f : Point 2 → ℝ) :
    charge G g (Fin.cons m l) x f = ∫ y, center G m g l x f y := by
  refine integral_congr_ae ?_
  filter_upwards [cons_almost hx] with y hy
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h := swap_head hs m (CurrentStressKernel.tensor a b) l (center_injective hy)
  rw [Fin.cons_self_tail] at h
  rw [h]

theorem charge_density (hs : IsSplit Δ Bj Bt P Q G) (g : Generator 2) (l : Fin n → Label)
    {h : ℝ} (hi : ∀ k, Function.Injective (D.point h x k)) :
    density D G g l x f h =ᵐ[volume] fun y => ∑ k, D.factor k h *
      ∑ a, ∑ b, fderiv ℝ f y (axis a) * g.velocity y b *
        G (n+3) (Fin.cons (CurrentStressKernel.tensor a b) (D.word l k))
          (Fin.cons y (D.point h x k)) := by
  filter_upwards [ae_all_iff.mpr fun k => cons_almost (hi k)] with y hy
  have he (k : ι) (T : Label) :
      G (n+3) (D.word (Fin.cons T l) k) (D.point h (Fin.cons (x 0) (Fin.cons y (Fin.tail x))) k) =
        G (n+3) (Fin.cons T (D.word l k)) (Fin.cons y (D.point h x k)) := by
    have hj := hy k
    have hr : Function.Injective (Fin.cons (x 0 + h • D.shift k)
        (Fin.cons (x 0 - h • D.shift k) (Fin.cons y (Fin.tail x))) : Config 2 (n+3)) := by
      refine ((rotor n).injective_comp _).mp ?_
      rw [cons_rotor]
      exact hj
    exact (rotate_head hs (spin (D.first k)) (spin (D.second k)) T l hr).symm
  simp only [density, value, he, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

/-- Size of the tested velocity. -/
private def mass (g : Generator 2) (f : Point 2 → ℝ) (y : Point 2) : ℝ :=
  ∑ a, ∑ b, |fderiv ℝ f y (axis a) * g.velocity y b|

private theorem mass_integrable (g : Generator 2) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Integrable (mass g f) := by
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => Integrable.abs ?_
  refine Continuous.integrable_of_hasCompactSupport ?_ (hc.fderiv_apply ℝ (axis a)).mul_right
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
    ((continuous_apply b).comp (velocity_smooth g).continuous)

private theorem density_near (hD : D.Splits G m) (g : Generator 2) (l : Fin n → Label)
    (hx : Function.Injective x) (hc : HasCompactSupport f)
    (he : ∀ i, f =ᶠ[𝓝 (x i)] fun _ => c i) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y, |density D G g l x f h y - center G m g l x f y| ≤
      δ * mass g f y := by
  let e := fun y : Point 2 => (Fin.cons (x 0) (Fin.cons y (Fin.tail x)) : Config 2 (n+2))
  have hm : Continuous e := by
    refine continuous_pi fun k => Fin.cases continuous_const (fun k => ?_) k
    exact Fin.cases continuous_id (fun _ => continuous_const) k
  have hi : ∀ q ∈ e '' tsupport (fderiv ℝ f), Function.Injective q := by
    rintro _ ⟨y, hy, rfl⟩
    refine center_injective (Current.Assembly.cons_injective hx ?_)
    rintro k rfl
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
    filter_upwards [(he k).eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]
    simp
  have ht (a b : Fin 3) := hD (n+1) (Fin.cons (CurrentStressKernel.tensor a b) l) []
    (e '' tsupport (fderiv ℝ f)) ((hc.fderiv (𝕜 := ℝ)).isCompact.image hm) hi δ hδ
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun b => ht a b] with h hh y
  simp only [density, center, ← Finset.sum_sub_distrib, ← mul_sub, mass, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  by_cases hy : y ∈ tsupport (fderiv ℝ f)
  · rw [abs_mul, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hh a b _ ⟨y, hy, rfl⟩).le (abs_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- The charges of the pair words converge to the charge of the original word. -/
theorem Splits.charge_tendsto (hD : D.Splits G m) (hs : IsSplit Δ Bj Bt P Q G)
    (g : Generator 2) (l : Fin n → Label) (hx : Function.Injective x) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (he : ∀ i, f =ᶠ[𝓝 (x i)] fun _ => c i) :
    Tendsto (fun h => ∑ k, D.factor k h * charge G g (D.word l k) (D.point h x k) f)
      (𝓝[>] 0) (𝓝 (charge G g (Fin.cons m l) x f)) := by
  have hci : Integrable (center G m g l x f) := by
    have hi := integrable_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ
      fun b _ => charge_integrable hs.smooth (Fin.cons m l) hx g hf hc he a b
    refine hi.congr ?_
    filter_upwards [cons_almost hx] with y hy
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h := swap_head hs m (CurrentStressKernel.tensor a b) l (center_injective hy)
    rw [Fin.cons_self_tail] at h
    rw [h]
  have hv : ∀ᶠ h in 𝓝[>] (0:ℝ), Integrable (density D G g l x f h) ∧
      ∑ k, D.factor k h * charge G g (D.word l k) (D.point h x k) f =
        ∫ y, density D G g l x f h y := by
    filter_upwards [D.distinct hx, D.captured he] with h hi hq
    have ht (k : ι) := (integrable_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ =>
        charge_integrable hs.smooth (D.word l k) (hi k) g hf hc (hq k) a b).const_mul
          (D.factor k h)
    have hd := charge_density (f := f) hs g l hi
    refine ⟨(integrable_finsetSum _ fun k _ => ht k).congr hd.symm, ?_⟩
    rw [integral_congr_ae hd, integral_finsetSum _ fun k _ => ht k]
    exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  rw [charge_center hs m g l hx]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hM : 0 ≤ ∫ y, mass g f y := integral_nonneg fun y =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  have hδ : 0 < ε / ((∫ y, mass g f y) + 1) := by positivity
  filter_upwards [hv, density_near hD g l hx hc he hδ] with h hh hn
  rw [hh.2, Real.dist_eq, ← integral_sub hh.1 hci]
  refine (norm_integral_le_of_norm_le
    (f := fun y => density D G g l x f h y - center G m g l x f y)
    ((mass_integrable g hf hc).const_mul (ε / ((∫ y, mass g f y) + 1)))
    (.of_forall fun y => ?_)).trans_lt ?_
  · rw [Real.norm_eq_abs]
    exact hn y
  rw [integral_const_mul, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hε

end Pairs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
