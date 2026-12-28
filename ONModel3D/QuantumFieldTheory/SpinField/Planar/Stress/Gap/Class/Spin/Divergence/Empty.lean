module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Coordinate.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts

/-!
# The multiplet charge vanishes off every separated insertion

Test each conserved column against the product of the cutoff and the
corresponding component of the velocity. Its derivative on the velocity
contributes only the trace, by symmetry and the Killing equation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Grading (Action)
open WardFlux (jac)
open WardFlux.Single (Killing)
open Tower.Charge (charge T Empty)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {R : Tower.Readings P} {S : Tower.Symmetry P} {A : Action P.carrier}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {ρ : E → ι}
    {m : ℕ} {y : Config 2 m} {p : Point 2} {V : Point 2 → Point 2} {g : Point 2 → ℝ}

/-- The test is compactly supported away from the spectator points. -/
theorem weak_column {F : Fin 3 → Point 2 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hf : ∀ a, ∀ x ∈ tsupport g, ContDiffAt ℝ ∞ (F a) x)
    (hd : ∀ x ∈ tsupport g, ∑ a, fderiv ℝ (F a) x (axis a) = 0) :
    Integrable (fun x => ∑ a, F a x * fderiv ℝ g x (axis a)) ∧
    (∫ x, ∑ a, F a x * fderiv ℝ g x (axis a)) = 0 := by
  have ht (a) := Response.transpose_integrable (axis a) hg hc (hf a)
  refine ⟨integrable_finsetSum _ (fun a _ => (ht a).1), ?_⟩
  rw [integral_finsetSum _ (fun a _ => (ht a).1)]
  simp only [(ht _).2.2, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun a _ => (ht a).2.1), neg_eq_zero]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  dsimp only [Pi.zero_apply]
  rw [← Finset.sum_mul]
  by_cases hx : x ∈ tsupport g
  · rw [hd _ hx, zero_mul]
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

private theorem contraction (K : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ a b, K a b = K b a) (ht : ∑ a, K a a = 0) (hk : Killing V) (x : Point 2) :
    ∑ a, ∑ b, K a b * jac V x b a = 0 := by
  obtain ⟨d,hd⟩ := hk x
  have he : (∑ a, ∑ b, K a b * jac V x b a) = ∑ a, ∑ b, K a b * jac V x a b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs b a]
  have hz : (∑ a, ∑ b, K a b * (jac V x a b + jac V x b a)) = 0 := by
    simp only [hd, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.sum_mul, ht, zero_mul]
  simp only [mul_add, Finset.sum_add_distrib] at hz
  linarith only [he,hz]

theorem smooth_head (hj : PointSource.Joint ν Y H)
    (l : Fin m → ι) (i : ι) (hp : Function.Injective (Fin.cons p y)) :
    ContDiffAt ℝ ∞ (fun x => H (m+1) (Fin.cons i l) (Fin.cons x y)) p := by
  have hm : ContDiff ℝ ∞ (fun q : Point 2 => (Fin.cons q y : Config 2 (m+1))) := by
    refine contDiff_pi.mpr fun j => ?_
    cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact contDiff_id
    exact contDiff_const
  exact (hj.analytic _ hp).contDiffAt.comp p hm.contDiffAt

variable {B : Action E} {L : Submodule ℝ E} {F : Fin 3 → Fin 3 → E}

theorem Multiplet.empty (hF : Multiplet B L F)
    (hdiv : ∀ k, B.divergence (fun i => F i k) = 0)
    (ht : Translation H ρ B L) (hj : PointSource.Joint ν Y H)
    (hn : Tendsto n atTop atTop) (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X) :
    Empty H (fun c => ρ (F c.1 c.2)) := by
  intro m l y V g hy hV hk hg hc hzero
  let K (a b : Fin 3) (x : Point 2) :=
    H (m+1) (Fin.cons (ρ (F a b)) l) (Fin.cons x y)
  let f (b : Fin 3) (x : Point 2) := g x * V x b
  have hs (x : Point 2) (hx : x ∈ tsupport g) : Function.Injective (Fin.cons x y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
    rintro ⟨j,rfl⟩
    exact notMem_tsupport_iff_eventuallyEq.mpr (hzero j) hx
  have hv (b : Fin 3) : ContDiff ℝ ∞ (fun x => V x b) := (contDiff_apply ℝ _ b).comp hV
  have ha (b) : tsupport (f b) ⊆ tsupport g := tsupport_mul_subset_left
  have hw (b) := weak_column (F := fun a => K a b) (g := f b) (hg.mul (hv b)) hc.mul_right
    (fun a x hx => smooth_head hj l _ (hs x (ha b hx)))
    (fun x hx => hF.divergence hdiv ht l (hs x (ha b hx))
      (Tower.Charge.origin_linear hj hn hρ l (hs x (ha b hx))) b)
  let Z (x : Point 2) := ∑ b, ∑ a, K a b x * fderiv ℝ (f b) x (axis a)
  have hz : (∫ x, Z x) = 0 := by
    unfold Z
    rw [integral_finsetSum _ (fun b _ => (hw b).1)]
    exact Finset.sum_eq_zero fun b _ => (hw b).2
  have hc' (x : Point 2) : g x * (∑ a, ∑ b, K a b x * jac V x b a) = 0 := by
    by_cases hx : x ∈ tsupport g
    · let L := (Tower.Charge.origin_linear hj hn hρ l (hs x hx)).mk' _
      have htr : ∑ a, K a a x = 0 := by
        change ∑ a, L (F a a) = 0
        rw [← map_sum, hF.trace, map_zero]
      rw [contraction (fun a b => K a b x) (fun a b => by unfold K; rw [hF.symmetric a b])
        htr hk x, mul_zero]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have he : charge H (fun c => ρ (F c.1 c.2)) l y V g = (∫ x, Z x) / 2 := by
    rw [charge, ← integral_div]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    have hd (a b : Fin 3) : fderiv ℝ (f b) x (axis a) =
        g x * jac V x b a + V x b * fderiv ℝ g x (axis a) := by
      unfold f
      rw [fderiv_fun_mul (hg.differentiable (by simp) x)
        ((hv b).differentiable (by simp) x), add_apply, smul_apply, smul_apply]
      rfl
    dsimp only [Z]
    rw [Finset.sum_comm]
    simp only [hd, mul_add, Finset.sum_add_distrib]
    have he' : (∑ a, ∑ b, K a b x * (g x * jac V x b a)) = 0 := by
      simpa only [Finset.mul_sum, mul_left_comm (g x)] using hc' x
    rw [he',zero_add]
    simp only [T,Tower.Charge.weight,Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold K
    ring
  rw [he,hz,zero_div]

theorem empty_of_filtration (h : Tier.Ward.Filtration R S A) (hs : Tower.ClosedSecant P)
    (hj : PointSource.Joint ν Y H) (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    {U : Fin 3 → Fin 3 → P.carrier}
    (hu : Multiplet A (Tier.sector A (P.quotient.space 3) 4 3) U) :
    Empty H (fun c => ρ (U c.1 c.2)) := by
  obtain ⟨B, hb⟩ := h.radial
  exact hu.empty (hu.conserved hb h.law (fun _ hy => (Tier.mem_sector.mp hy).2.1))
    (translation_of_filtration h hs hj hd hρ) hj R.growing
    (P := P.quotient) (fun x => hρ x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
