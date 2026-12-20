module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ComplexContractive
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointInput

/-! The ordered product (4) of the time continuation argument.
Each position carries its own component label. Time evolution and
spatial translations act on the same reflected Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Rotation QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Rotation.Kernel N}
  {i : Fin 3} {h : Reflected M (coordinateFieldMirror i)} {V : PointFamily h K}

def region (k : ℕ) (t : ℝ) := {z : Fin k → ℂ | ∀ j, t < (z j).re}

theorem region_open (k : ℕ) (t : ℝ) : IsOpen (region k t) := by
  rw [region,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))

def link (h : Reflected M (coordinateFieldMirror i)) (z : ℂ) (y : Plane) :
    h.gram.Space →L[ℂ] h.gram.Space :=
  (h.complexTime (normal (axis_forward i)) z).comp (orbit h 0 y)

theorem link_real (h : Reflected M (coordinateFieldMirror i))
    {t : ℝ} (ht : 0 < t) (y : Plane) (x : h.gram.Space) :
    link h (t : ℂ) y x = orbit h t y x := by
  rw [link,ContinuousLinearMap.comp_apply,h.complexTime_real _ _ ht,
    ← timeAt_pos h _ _ ht.le,timeAt_orbit]

theorem link_contraction (h : Reflected M (coordinateFieldMirror i))
    {z : ℂ} (hz : 0 < z.re) (y : Plane) (x : h.gram.Space) :
    ‖link h z y x‖ ≤ ‖x‖ := by
  refine ((h.complexTime _ z).le_opNorm (orbit h 0 y x)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.complexTime_contractive _ z hz)).trans
    (h.translate_contraction _ x)

variable (A : TimeCutoff V) (t R : ℝ)

/-- The final point acts first on the vacuum. Each earlier point has
one gap to its right. -/
def vector : (k : ℕ) → (Fin (k+1) → Fin N) → (Fin k → ℂ) → (Fin k → Plane) → h.gram.Space
  | 0, l, _, _ => A.op (l 0) t R V.vacuum
  | k+1, l, z, y => A.op (l 0) t R (link h (z 0 - t) (y 0)
      (vector k (Fin.tail l) (Fin.tail z) (Fin.tail y)))

def product (k : ℕ) (l : Fin (k+1) → Fin N) (z : Fin k → ℂ) (y : Fin k → Plane) : ℂ :=
  ⟪V.vacuum, vector A t R k l z y⟫_ℂ

theorem vector_bound (ht : 0 < t) (hR : 0 ≤ R)
    (k : ℕ) (l : Fin (k+1) → Fin N) (z : Fin k → ℂ) (y : Fin k → Plane)
    (hz : z ∈ region k t) : ‖vector A t R k l z y‖ ≤ R^(k+1) := by
  induction k with
  | zero =>
    rw [vector]
    refine ((A.op _ t R).le_opNorm _).trans ?_
    rw [V.norm_vacuum,mul_one,pow_one]
    exact A.norm_le _ _ _ ht hR
  | succ k ih =>
    have hx : 0 < (z 0 - (t : ℂ)).re := by simpa using sub_pos.mpr (hz 0)
    rw [vector,pow_succ,mul_comm (R ^ (k+1))]
    refine ((A.op _ t R).le_opNorm _).trans (mul_le_mul (A.norm_le _ _ _ ht hR)
      ((link_contraction h hx _ _).trans ?_) (norm_nonneg _) hR)
    exact ih _ _ _ (fun j => hz j.succ)

theorem product_bound (ht : 0 < t) (hR : 0 ≤ R)
    (k : ℕ) (l : Fin (k+1) → Fin N) (z : Fin k → ℂ) (y : Fin k → Plane)
    (hz : z ∈ region k t) : ‖product A t R k l z y‖ ≤ R^(k+1) := by
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [V.norm_vacuum,one_mul]
  exact vector_bound A t R ht hR _ _ _ _ hz

theorem vector_holomorphic (k : ℕ) (l : Fin (k+1) → Fin N) (y : Fin k → Plane) :
    DifferentiableOn ℂ (fun z => vector A t R k l z y) (region k t) := by
  induction k with
  | zero => exact differentiableOn_const _
  | succ k ih =>
    have hd : Differentiable ℂ (fun z : Fin (k+1) → ℂ => Fin.tail z) :=
      differentiable_pi.mpr fun j => differentiable_apply j.succ
    have hu := (ih (Fin.tail l) (Fin.tail y)).comp hd.differentiableOn
      (show Set.MapsTo _ (region (k+1) t) _ from fun _ hz j => hz j.succ)
    have hτ : DifferentiableOn ℂ (fun z : Fin (k+1) → ℂ =>
        h.complexTime (normal (axis_forward i)) (z 0 - t)) (region (k+1) t) :=
      (h.differentiable_complexTime _).comp
        ((differentiable_apply 0).differentiableOn.sub_const (t : ℂ))
        (fun _ hz => by simpa using sub_pos.mpr (hz 0))
    exact (A.op (l 0) t R).differentiable.comp_differentiableOn
      (hτ.clm_apply ((orbit h 0 (y 0)).differentiable.comp_differentiableOn hu))

theorem product_holomorphic (k : ℕ) (l : Fin (k+1) → Fin N) (y : Fin k → Plane) :
    DifferentiableOn ℂ (fun z => product A t R k l z y) (region k t) :=
  (innerSL ℂ V.vacuum).differentiable.comp_differentiableOn
    (vector_holomorphic A t R k l y)

theorem vector_continuous (k : ℕ) (l : Fin (k+1) → Fin N) :
    ContinuousOn (fun p : (Fin k → ℂ) × (Fin k → Plane) => vector A t R k l p.1 p.2)
      (region k t ×ˢ Set.univ) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    let X := (Fin (k+1) → ℂ) × (Fin (k+1) → Plane)
    let F (p : X) := (Fin.tail p.1,Fin.tail p.2)
    have hc : Continuous F :=
      (continuous_pi (fun j => (continuous_apply j.succ).comp continuous_fst)).prodMk
        (continuous_pi (fun j => (continuous_apply j.succ).comp continuous_snd))
    have hv := (ih (Fin.tail l)).comp hc.continuousOn
      (show Set.MapsTo F (region (k+1) t ×ˢ Set.univ) _ from
        fun _ hx => ⟨fun j => hx.1 j.succ,Set.mem_univ _⟩)
    have hy : Continuous (fun p : X => orbitOffset i 0 (p.2 0)) :=
      (continuous_orbitOffset i).comp
        (continuous_const.prodMk ((continuous_apply 0).comp continuous_snd))
    have hu := h.continuous_translate_joint.comp_continuousOn (hv.prodMk hy.continuousOn)
    have hz : Continuous (fun p : X => p.1 0 - (t : ℂ)) :=
      ((continuous_apply 0).comp continuous_fst).sub continuous_const
    have ht := (h.continuous_complexTime (normal (axis_forward i))).comp hz.continuousOn
      (show Set.MapsTo _ (region (k+1) t ×ˢ Set.univ) _ from
        fun _ hx => by simpa using sub_pos.mpr (hx.1 0))
    exact (A.op (l 0) t R).continuous.comp_continuousOn (ht.clm_apply hu)

theorem product_continuous (k : ℕ) (l : Fin (k+1) → Fin N) :
    ContinuousOn (fun p : (Fin k → ℂ) × (Fin k → Plane) => product A t R k l p.1 p.2)
      (region k t ×ˢ Set.univ) :=
  continuousOn_const.inner (vector_continuous A t R k l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
