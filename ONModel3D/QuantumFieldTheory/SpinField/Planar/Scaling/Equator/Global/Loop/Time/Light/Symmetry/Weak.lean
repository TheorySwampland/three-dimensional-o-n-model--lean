module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak

/-! # Weak limits of the two legs of a spatially split pair -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open scoped InnerProductSpace


open Filter
open Lower.Splitting (Product pair rep inner_pair ext_pair ext_rep rep_pair)
open Edge (weak weak_inner)
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {V : Ultrafilter ι}
    {X Y : ι → H →L[ℂ] H} {K L : ℝ}

theorem weak_mem (h : ∀ i, ‖X i‖ ≤ K) (ha : ∀ᶠ i in V, X i ∈ A) :
    weak V X h ∈ A := by
  rw [← VonNeumannAlgebra.commutant_commutant A]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun C hc =>
    ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun v => ?_
  change ⟪v,C (weak V X h y)⟫_ℂ = ⟪v,weak V X h (C y)⟫_ℂ
  rw [← C.adjoint_inner_left]
  apply tendsto_nhds_unique (weak_inner V X h (C.adjoint v) y)
  refine (weak_inner V X h v (C y)).congr' ?_
  filter_upwards [ha] with i hi
  rw [C.adjoint_inner_left]
  exact congrArg (fun T : H →L[ℂ] H => ⟪v,T y⟫_ℂ)
    (VonNeumannAlgebra.mem_commutant_iff.mp hc _ hi)

private theorem weak_left (V : Ultrafilter ι) (h : ∀ i, ‖X i‖ ≤ K) (x y : H) :
    Tendsto (fun i => ⟪X i x,y⟫_ℂ) V (𝓝 ⟪weak V X h x,y⟫_ℂ) := by
  simpa only [← starRingEnd_apply,inner_conj_symm] using (weak_inner V X h y x).star

/-- In a spatial tensor representation, weak convergence on each bounded
side suffices to pass to the limit in their joint vacuum coefficient. -/
theorem split_inner (e : H ≃ₗᵢ[ℂ] Product H)
    (he : ∀ a ∈ A, ∀ b ∈ B, ∀ x, e (a (b x)) = rep a b (e x))
    (V : Ultrafilter ι) (hx : ∀ i, ‖X i‖ ≤ K) (hy : ∀ i, ‖Y i‖ ≤ L)
    (ha : ∀ i, X i ∈ A) (hb : ∀ i, Y i ∈ B) (Ω : H) :
    Tendsto (fun i => ⟪X i Ω,Y i Ω⟫_ℂ) V
      (𝓝 ⟪weak V X hx Ω,weak V Y hy Ω⟫_ℂ) := by
  let Z := fun i => star (X i) * Y i
  have hz (i) : ‖Z i‖ ≤ K*L := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hy i) (norm_nonneg _)
      ((norm_nonneg _).trans (hx i)))
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.adjoint.norm_map _).trans_le (hx i)
  let T := weak V Z hz
  let P := weak V X hx
  let Q := weak V Y hy
  have hp : P ∈ A := weak_mem hx (.of_forall ha)
  have hq : Q ∈ B := weak_mem hy (.of_forall hb)
  have hpure (a : H →L[ℂ] H) (ha' : a ∈ A) (b : H →L[ℂ] H) (hb' : b ∈ B)
      (x y v w : H) :
      ⟪e ((star a * b) (e.symm (pair x y))),pair v w⟫_ℂ =
        ⟪x,a v⟫_ℂ * ⟪b y,w⟫_ℂ := by
    rw [mul_apply_eq_comp,he _ (star_mem ha') _ hb',e.apply_symm_apply,rep_pair,inner_pair,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  let lift := fun C : H →L[ℂ] H => e.conjStarAlgEquiv C
  have ht : lift T = lift (star P * Q) := by
    apply ext_rep
    intro x y
    apply ext_pair
    intro v w
    change ⟪e (T (e.symm (pair x y))),pair v w⟫_ℂ =
      ⟪e ((star P * Q) (e.symm (pair x y))),pair v w⟫_ℂ
    rw [hpure _ hp _ hq, e.inner_map_eq_flip]
    apply tendsto_nhds_unique (weak_left V hz (e.symm (pair x y)) (e.symm (pair v w)))
    refine ((weak_inner V X hx x v).mul (weak_left V hy y w)).congr' ?_
    exact .of_forall fun i => by
      dsimp only [Z]
      rw [← hpure _ (ha i) _ (hb i),e.inner_map_eq_flip]
  have hT : T = star P * Q := e.conjStarAlgEquiv.injective ht
  have hh : Tendsto (fun i => ⟪Ω,Z i Ω⟫_ℂ) V (𝓝 ⟪Ω,T Ω⟫_ℂ) := weak_inner V Z hz Ω Ω
  rw [hT] at hh
  simpa only [Z,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
