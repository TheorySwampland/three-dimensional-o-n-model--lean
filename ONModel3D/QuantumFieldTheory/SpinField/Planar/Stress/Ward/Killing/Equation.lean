module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Field
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coordinate derivatives of the conformal Killing equation
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single.Killing

open QFTInfra.Foundation QFTInfra.CFT
open scoped ContDiff


variable {f g : Point 2 → ℝ} {V : Point 2 → Point 2}

def delta (i j : Fin 3) : ℝ := if i = j then 1 else 0

def along (i : Fin 3) (f : Point 2 → ℝ) (x : Point 2) := fderiv ℝ f x (axis i)

theorem smooth_along (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (along i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem along_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Point 2) :
    along i (fun z => f z + g z) x = along i f x + along i g x := by
  simp only [along, fderiv_fun_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), add_apply]

theorem along_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Point 2) :
    along i (fun z => f z - g z) x = along i f x - along i g x := by
  simp only [along, fderiv_fun_sub (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), sub_apply]

theorem along_mul (hf : ContDiff ℝ ∞ f) (r : ℝ) (i : Fin 3) (x : Point 2) :
    along i (fun z => r * f z) x = r * along i f x := by
  simp only [along, ((hf.differentiable (by simp) x).hasFDerivAt.const_mul r).fderiv,
    smul_apply, smul_eq_mul]

theorem along_apply (i j : Fin 3) (x : Point 2) :
    along i (fun z => z j) x = delta i j := by
  rw [along, (hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv, ContinuousLinearMap.proj_apply]
  simp [axis, delta, Pi.single_apply, eq_comm]

theorem along_comm (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : Point 2) :
    along i (along j f) x = along j (along i f) x := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he (a b : Fin 3) : along a (along b f) x =
      fderiv ℝ (fderiv ℝ f) x (axis a) (axis b) := by
    have hd := h.hasFDerivAt.clm_apply (hasFDerivAt_const (axis (d := 2) b) x)
    unfold along
    rw [hd.fderiv]
    simp
  rw [he, he]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem equal (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h₀ : f 0 = g 0)
    (h : ∀ i x, along i f x = along i g x) : f = g := by
  refine eq_of_fderiv_eq (hf.differentiable (by simp)) (hg.differentiable (by simp))
    (fun x => ?_) 0 h₀
  ext1 u
  rw [← ward_directional (fderiv ℝ f x) u, ← ward_directional (fderiv ℝ g x) u]
  exact Finset.sum_congr rfl fun i _ => congrArg (u i • ·) (h i x)

/-- A single diagonal component is the infinitesimal scale factor. -/
def rate (V : Point 2 → Point 2) (x : Point 2) := jac V x 0 0

def slot (V : Point 2 → Point 2) (a b : Fin 3) (x : Point 2) := jac V x a b

theorem smooth_slot (hV : ContDiff ℝ ∞ V) (a b : Fin 3) :
    ContDiff ℝ ∞ (slot V a b) :=
  smooth_along (contDiff_pi.mp hV a) b

theorem smooth_rate (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (rate V) :=
  smooth_slot hV 0 0

theorem equation (hk : Killing V) (a b : Fin 3) (x : Point 2) :
    slot V a b x + slot V b a x = (2 * delta a b) * rate V x := by
  obtain ⟨d,h⟩ := hk x
  unfold slot rate delta
  rw [h a b, ← show 2 * jac V x 0 0 = d by simpa [two_mul] using h 0 0]
  split <;> ring

theorem differentiated (hk : Killing V) (hV : ContDiff ℝ ∞ V) (a b c : Fin 3) (x : Point 2) :
    along c (slot V a b) x + along c (slot V b a) x =
      (2 * delta a b) * along c (rate V) x := by
  have h := funext (equation hk a b)
  rw [← along_add (smooth_slot hV _ _) (smooth_slot hV _ _),
    ← along_mul (smooth_rate hV), h]

theorem symmetry (hV : ContDiff ℝ ∞ V) (a b c : Fin 3) (x : Point 2) :
    along c (slot V a b) x = along b (slot V a c) x :=
  along_comm (contDiff_pi.mp hV a) c b x

theorem hessian (hk : Killing V) (hV : ContDiff ℝ ∞ V) (a b c : Fin 3) (x : Point 2) :
    along c (slot V a b) x =
      delta a b * along c (rate V) x + delta a c * along b (rate V) x -
        delta b c * along a (rate V) x := by
  linarith only [differentiated hk hV a b c x, differentiated hk hV a c b x,
    differentiated hk hV b c a x, symmetry hV a b c x, symmetry hV b a c x,
    symmetry hV c a b x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single.Killing
end
