module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Freeze

/-! The logarithmic walk uses only walls seen inside the original visit.
All rates use the same interval, physical vector and bound on its curl. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter
open Peak Peak.Curvature

def Initial (ν : Grid.Law) (R M : ℝ) (V : Fin 3 → Observable) (a : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ u ∈ Icc (exp (-M)) (exp M),
    (∀ i, Reading ν (u*R/2) (V i)) ∧ Polar V ∧
      m (u*R) V ≤ a r * (u^4)⁻¹ * max (u^r) (u^(-r))

def Curl (R M : ℝ) (V : Fin 3 → Observable) : Prop :=
  ∀ u ∈ Icc (exp (-M)) (exp M), Curled (u*R) V (exp (-(2*M)))

variable {g : Control} {ν : Grid.Law} {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {T K t₀ β L R t : ℝ} {V : Fin 3 → Observable} {b : ℝ → ℝ}

theorem Access.mono (h : Access g ν Y O T) {T' : ℝ} (hT : T ≤ T') :
    Access g ν Y O T' :=
  ⟨h.start.trans hT,fun t ht => h.large t (hT.trans ht),fun t ht => h.scale t (hT.trans ht),
    fun t ht => h.transfer t (hT.trans ht)⟩

theorem Access.data (h : Access g ν Y O T) (hν : IsFreeBoundaryState betaChi ν)
    (hg : K+2 ≤ g.C) (hβ : 0 < β) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hK : ∀ s ≥ t₀, b s ≤ K)
    (hL : T ≤ L) (hY : ∀ s ∈ Icc L R, Y s ∈ O) (ht : t ∈ Icc L R)
    (hd : g.span ≤ g.c * Peak.Curvature.scale β L R t)
    (hV : Initial ν (exp t) (Peak.Curvature.scale β L R t) V (fun r => amplitude b t₀ β r L R t))
    (hc : Curl (exp t) (Peak.Curvature.scale β L R t) V) :
    Data g ν (exp t) (Peak.Curvature.scale β L R t) V (fun r => amplitude b t₀ β r L R t) := by
  let M := Peak.Curvature.scale β L R t
  have ht₁ := h.start.trans (hL.trans ht.1)
  have hM : 0 ≤ M := le_min (rpow_nonneg (zero_le_one.trans ht₁) _)
    (le_min (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))
  have he (x : ℝ) : shell (exp t) x = exp (x+t) := (exp_add ..).symm
  have hu {x : ℝ} (hx : x ∈ Icc (-M) M) : exp x ∈ Icc (exp (-M)) (exp M) :=
    ⟨exp_le_exp.mpr hx.1,exp_le_exp.mpr hx.2⟩
  refine ⟨hν,exp_pos _,hM,hd,?_,?_,?_,fun _ hr => amplitude_bounds hg hβ hb hK ht₁ ht.1 ht.2 hr,
    fun x hx => (hV 0 le_rfl _ (hu hx)).1,
    (hV 0 le_rfl _ (hu (x := 0) ⟨neg_nonpos.mpr hM,hM⟩)).2.1,?_,?_⟩
  · intro x hx
    rw [he]
    exact h.large _ (hL.trans (step_time hx).1)
  · intro x hx
    rw [he]
    exact h.scale _ (hL.trans (step_time hx).1) (hY _ (step_time hx))
  · intro x hx X hX y hy
    have hxy := shell_mono (exp_pos t) hy
    rw [he x] at hX hxy ⊢
    exact h.transfer _ (hL.trans (step_time hx).1) X hX _ hxy
  · intro x hx
    rw [neg_mul]
    exact hc _ (hu hx)
  intro x hx r hr
  rw [budget_eq _ _ _ hr.1.le]
  exact (hV r hr.1.le _ (hu hx)).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
