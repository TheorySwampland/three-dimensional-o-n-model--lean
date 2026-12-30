module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A low expansion may use polynomial tests. Approximating each by a bounded test costs only the error in the one-step norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T D : E →L[ℝ] E} {q q₀ θ θe ε M L C : ℝ} {v : E} {P : Submodule ℝ E}

def Kills (D : E →L[ℝ] E) (v : E) (P : Submodule ℝ E) : Prop :=
  ∀ x ∈ P, ⟪v,x⟫_ℝ = 0 → D x = 0

theorem Kills.estimate (hd : Kills D v P) (ht : ‖T-D‖ ≤ θ)
    (x : E) (hx : x ∈ P) (hz : ⟪v,x⟫_ℝ = 0) : ‖T x‖ ≤ θ * ‖x‖ := by
  have h := (T-D).le_of_opNorm_le ht x
  rwa [_root_.sub_apply,hd x hx hz,sub_zero] at h

variable [Fintype ι] {f g : ι → E} {B : (ι → ℝ) →L[ℝ] E}

theorem probe_distance (hε : 0 ≤ ε) (hf : ∀ i, ‖g i-f i‖ ≤ ε) :
    ‖probe g - probe f‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hε (norm_nonneg _))).mpr fun i => ?_
  change ‖⟪g i,x⟫_ℝ - ⟪f i,x⟫_ℝ‖ ≤ _
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hf i) (norm_nonneg _))

theorem bounded_remainder (ht : ‖T-B.comp (probe g)‖ ≤ q₀)
    (hm : ‖B‖ ≤ M) (hε : 0 ≤ ε) (hf : ∀ i, ‖g i-f i‖ ≤ ε) (hq : q₀ + M*ε ≤ q) :
    ‖T-B.comp (probe f)‖ ≤ q := by
  have he : T-B.comp (probe f) = T-B.comp (probe g) + B.comp (probe g-probe f) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [_root_.add_apply,_root_.sub_apply,ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ht ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hm (probe_distance hε hf) (norm_nonneg _) ((norm_nonneg _).trans hm)))).trans hq)

theorem bounded_power (ht : ‖T-B.comp (probe f)‖ ≤ q) (hm : ‖B‖ ≤ M)
    (hq : 0 ≤ q) (hl : 0 ≤ L) (hc : 1 ≤ C) (hy : M*L + q*C ≤ C)
    (u : E) (a : ℝ) (ha : 0 ≤ a) (hu : ∀ n : ℕ, ∀ i, |⟪f i,(T^n) u⟫_ℝ| ≤ L*a)
    (m : ℕ) : ‖(T^m) u‖ ≤ C * (a + q^m * ‖u‖) := by
  refine high_power hq hc hy ha (fun n => ?_) m
  let x := (T^n) u
  have he : T x = B (probe f x) + (T-B.comp (probe f)) x := by
    change T x = B (probe f x) + (T x - B (probe f x))
    abel
  have hs := B.le_of_opNorm_le hm (probe f x)
  have h := probe_le (mul_nonneg hl ha) (hu n)
  change ‖T x‖ ≤ M*L*a + q*‖x‖
  rw [he,mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (hs.trans (mul_le_mul_of_nonneg_left h
    ((norm_nonneg _).trans hm))) ((T-B.comp (probe f)).le_of_opNorm_le ht x))

theorem build {D₀ D₁ : E →L[ℝ] E}
    (hs : Symmetric T) (hv : T v = v) (hp : ∀ x ∈ P, T x ∈ P)
    (hk : Kills D₀ v ⊤) (hk' : Kills D₁ v P)
    (hd : ‖T-D₀‖ ≤ θ) (hd' : ‖T-D₁‖ ≤ θe)
    (ht : ‖T-B.comp (probe f)‖ ≤ q) (hm : ‖B‖ ≤ M)
    (hl : 0 ≤ L) (hc : 1 ≤ C) (hy : M*L + q*C ≤ C) :
    Estimate T v P f q θ θe L C := by
  refine ⟨bounded_power ht hm ((norm_nonneg _).trans ht) hl hc hy,?_,?_⟩
  · exact fun u hu m => gap_power hs hv ⊤ (fun _ _ => trivial) ((norm_nonneg _).trans hd)
      (hk.estimate hd) (u := u) trivial hu m
  exact fun _ hu hz m => gap_power hs hv P hp ((norm_nonneg _).trans hd') (hk'.estimate hd') hu hz m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
