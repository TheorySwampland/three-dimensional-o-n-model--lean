module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Quadrature

/-! The integrated block prediction acts on the symmetric potential
through its inclusion in the ordinary test space. The observed
posterior only needs coefficientwise causality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference.Action Reference.Action.Series

variable {ι : Type} [DecidableEq ι] {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V]
    {R : Module.End ℝ V} {A : Series ι V → (ι →₀ ℕ) → Module.End ℝ V}

def scale (t : ℝ) (x : Series ι V) := linear (t • LinearMap.id : Module.End ℝ V) x

theorem scale_zero (t : ℝ) {x : Series ι V} (hx : term 0 x = 0) :
    term 0 (scale t x) = 0 := by rw [scale,term_linear,hx,map_zero]

def average (A : Series ι V → (ι →₀ ℕ) → Module.End ℝ V) (x : Series ι V)
    (d : ι →₀ ℕ) := Quadrature.integrate d.degree fun t => A (scale t x) d

theorem Prediction.average (h : Prediction R A) : Prediction R (average A) := by
  constructor
  · intro x hx
    unfold Center.average
    simp_rw [fun t => h.initial _ (scale_zero t hx),Quadrature.constant]
  intro x y hx hy d he
  unfold Center.average
  refine congrArg _ (funext fun t => ?_)
  exact h.causal _ _ (scale_zero t hx) (scale_zero t hy) d (he.linear _)

variable (I B : E →ₗ[ℝ] V) (C : V →ₗ[ℝ] E)

def compressed (A : Series ι V → (ι →₀ ℕ) → Module.End ℝ V)
    (x : Series ι E) (d : ι →₀ ℕ) := C.comp ((A (linear I x) d).comp B)

theorem Prediction.compressed (h : Prediction R A) :
    Prediction (C.comp (R.comp B)) (compressed I B C A) := by
  constructor
  · intro x hx
    rw [Center.compressed,h.initial _ (by rw [term_linear,hx,map_zero])]
  intro x y hx hy d he
  unfold Center.compressed
  rw [h.causal _ _ (by rw [term_linear,hx,map_zero]) (by rw [term_linear,hy,map_zero])
    d (he.linear I)]

theorem compressed_lift (A : Series ι V → (ι →₀ ℕ) → Module.End ℝ V) (x : Series ι E) :
    lift (compressed I B C A x) x = linear C (lift (A (linear I x)) (linear B x)) := by
  apply Series.ext
  intro d
  simp only [lift_term,term_linear,map_sum,compressed,LinearMap.comp_apply]

variable [Fintype ι] {G : Module.End ℝ E} {U : ι → E} {J : ι → E →ₗ[ℝ] ℝ}

theorem Prediction.integrated (h : Prediction R A) (hp : Splits (C.comp (R.comp B)) U J G) :
    ∃ W F, Graph U J (fun x => linear C (lift (Center.average A (linear I x)) (linear B x))) W F := by
  have he : (fun x : Series ι E => lift (Center.compressed I B C (Center.average A) x) x) =
      fun x => linear C (lift (Center.average A (linear I x)) (linear B x)) :=
    funext (compressed_lift I B C _)
  rw [← he]
  exact (h.average.compressed I B C).graph hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
