module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Flux.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Flux.Permute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts

/-! # The local law under linear combinations in one slot

The charge and the variation are linear in every polarization. A label
which is a linear combination of others inherits their local law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical QFTInfra.CFT QFTInfra.Foundation
open Stress.Fixed.Construction.Response (integrable_weight)
open Filter MeasureTheory
open scoped Topology ContDiff

variable {G : Mixed} {Δ : ℝ} {n : ℕ} {x : Config 2 n} {ι : Type} [Fintype ι]

/-- The charge density vanishes near all insertions and at infinity. -/
theorem charge_integrable (hs : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (l : Fin n → Label) (hx : Function.Injective x) (g : Generator 2) {f : Point 2 → ℝ}
    {c : Fin n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : ∀ i, f =ᶠ[𝓝 (x i)] fun _ => c i) (a b : Fin 3) :
    Integrable fun y => fderiv ℝ f y (axis a) * g.velocity y b *
      G (n+1) (Fin.cons (CurrentStressKernel.tensor a b) l) (Fin.cons y x) := by
  have hi := integrable_weight (φ := fun y => fderiv ℝ f y (axis a))
    (F := fun y => g.velocity y b *
      G (n+1) (Fin.cons (CurrentStressKernel.tensor a b) l) (Fin.cons y x))
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (axis a)) ?_
  · exact hi.congr (.of_forall fun y => by dsimp only; ring)
  intro y hy
  have hn : ∀ k, y ≠ x k := by
    rintro k rfl
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
    filter_upwards [(he k).eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]
    simp
  have hm : Continuous fun z : Point 2 => (Fin.cons z x : Config 2 (n+1)) :=
    continuous_pi fun k => Fin.cases continuous_id (fun _ => continuous_const) k
  exact ((continuous_apply b).comp (velocity_smooth g).continuous).continuousAt.mul
    (((hs _ _).contDiffAt ((UniqueCFT.isOpen_distinct_config _).mem_nhds
      (Current.Assembly.cons_injective hx hn))).continuousAt.comp
        (f := fun z : Point 2 => (Fin.cons z x : Config 2 (n+1))) hm.continuousAt)

theorem charge_combine (hG : IsPolarized G) (l : Fin n → Label) (i : Fin n) (m : Label)
    (a : ι → ℝ) (q : ι → Label)
    (hl : ∀ {N : ℕ} (w : Fin N → Label) (y : Config 2 N), Function.Injective y → ∀ j,
      G N (Function.update w j m) y = ∑ k, a k * G N (Function.update w j (q k)) y)
    (hx : Function.Injective x) (g : Generator 2) {f : Point 2 → ℝ} {c : Fin n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (he : ∀ i, f =ᶠ[𝓝 (x i)] fun _ => c i) :
    charge G g (Function.update l i m) x f =
      ∑ k, a k * charge G g (Function.update l i (q k)) x f := by
  have hi (k : ι) := integrable_finsetSum Finset.univ fun s _ =>
    integrable_finsetSum Finset.univ fun t _ =>
      charge_integrable hG.smooth (Function.update l i (q k)) hx g hf hc he s t
  simp only [charge, ← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => (hi k).const_mul (a k)]
  refine integral_congr_ae ?_
  filter_upwards [cons_almost hx] with y hy
  have hq (s t : Fin 3) :
      G (n+1) (Fin.cons (CurrentStressKernel.tensor s t) (Function.update l i m)) (Fin.cons y x) =
        ∑ k, a k * G (n+1) (Fin.cons (CurrentStressKernel.tensor s t)
          (Function.update l i (q k))) (Fin.cons y x) := by
    simp only [Fin.cons_update]
    exact hl _ _ hy i.succ
  simp only [hq, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring

theorem response_combine (hG : IsPolarized G) (l : Fin n → Label) (i : Fin n) (m : Label)
    (a : ι → ℝ) (q : ι → Label)
    (hw : ∀ k, CurrentStressKernel.dimension (fun _ => Δ) (q k) =
      CurrentStressKernel.dimension (fun _ => Δ) m)
    (hl : ∀ {N : ℕ} (w : Fin N → Label) (y : Config 2 N), Function.Injective y → ∀ j,
      G N (Function.update w j m) y = ∑ k, a k * G N (Function.update w j (q k)) y)
    (hr : ∀ (R : Frame 2) {N : ℕ} (w : Fin N → Label) (y : Config 2 N),
      Function.Injective y → ∀ j, G N (Function.update w j (CurrentStressKernel.rotate R m)) y =
        ∑ k, a k * G N (Function.update w j (CurrentStressKernel.rotate R (q k))) y)
    (hx : Function.Injective x) (g : Generator 2) (j : Fin n) :
    response G Δ g (Function.update l i m) x j =
      ∑ k, a k * response G Δ g (Function.update l i (q k)) x j := by
  have hd (w : Fin n → Label) :
      DifferentiableAt ℝ (fun p => G n w (Function.update x j p)) (x j) := by
    have hu := (hasFDerivAt_update (𝕜 := ℝ) x (i := j) (x j)).differentiableAt
    refine DifferentiableAt.comp (x j) (g := G n w) ?_ hu
    rw [Function.update_eq_self]
    exact ((hG.smooth n w).contDiffAt ((UniqueCFT.isOpen_distinct_config n).mem_nhds
      (show Function.Injective x from hx))).differentiableAt (by simp)
  have he : (fun p => G n (Function.update l i m) (Function.update x j p)) =ᶠ[𝓝 (x j)]
      fun p => ∑ k, a k * G n (Function.update l i (q k)) (Function.update x j p) := by
    filter_upwards [update_near hx j] with p hp
    exact hl l _ hp i
  have h₁ : fderiv ℝ (fun p => G n (Function.update l i m) (Function.update x j p)) (x j)
      (g.velocity (x j)) = ∑ k, a k * fderiv ℝ
        (fun p => G n (Function.update l i (q k)) (Function.update x j p)) (x j)
          (g.velocity (x j)) := by
    rw [he.fderiv_eq, fderiv_fun_sum fun k _ => (hd _).const_mul (a k), sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_const_mul (hd _), smul_apply, smul_eq_mul]
  have h₂ (k : ι) : CurrentStressKernel.dimension (fun _ => Δ) (Function.update l i (q k) j) =
      CurrentStressKernel.dimension (fun _ => Δ) (Function.update l i m j) := by
    by_cases h : j = i
    · subst j
      simp only [Function.update_self, hw]
    · simp only [Function.update_of_ne h]
  have h₃ : G n (Function.update (Function.update l i m) j
      (CurrentStressKernel.rotate (g.rotation (x j)) (Function.update l i m j))) x =
      ∑ k, a k * G n (Function.update (Function.update l i (q k)) j
        (CurrentStressKernel.rotate (g.rotation (x j)) (Function.update l i (q k) j))) x := by
    by_cases h : j = i
    · subst j
      simp only [Function.update_self, Function.update_idem]
      exact hr _ l x hx i
    · simp only [Function.update_of_ne h, Function.update_comm (Ne.symm h)]
      exact hl _ x hx i
  simp only [response, h₂]
  rw [h₁, h₃, hl l x hx i, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A label which is a linear combination of others inherits their local law. -/
theorem localLaw_combine (hG : IsPolarized G) {ι : Type} [Fintype ι] {n : ℕ}
    (l : Fin n → Label) (i : Fin n) (m : Label) (a : ι → ℝ) (q : ι → Label)
    (hw : ∀ k, CurrentStressKernel.dimension (fun _ => Δ) (q k) =
      CurrentStressKernel.dimension (fun _ => Δ) m)
    (hl : ∀ {N : ℕ} (w : Fin N → Label) (y : Config 2 N), Function.Injective y → ∀ j,
      G N (Function.update w j m) y = ∑ k, a k * G N (Function.update w j (q k)) y)
    (hr : ∀ (R : Frame 2) {N : ℕ} (w : Fin N → Label) (y : Config 2 N),
      Function.Injective y → ∀ j, G N (Function.update w j (CurrentStressKernel.rotate R m)) y =
        ∑ k, a k * G N (Function.update w j (CurrentStressKernel.rotate R (q k))) y)
    (h : ∀ k, LocalLaw G Δ (Function.update l i (q k))) :
    LocalLaw G Δ (Function.update l i m) := by
  intro x hx g f c hf hc he
  rw [charge_combine hG l i m a q hl hx g hf hc he]
  simp only [fun k => h k x hx g f c hf hc he, response_combine hG l i m a q hw hl hr hx g,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
