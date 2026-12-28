module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Action

/-! # The two-shell reading in a lattice reflection form -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Visitor (unitShell compact_unitShell)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {V : ι → PointSource n}
    {i : ι} {τ : Fin 3 × Fin 3 → ι} {A : Point 2 → Tensor} {k : ℕ}
    {t p : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {H : PointSource.Collection ι} {m : ℕ}


open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable {ρ : ι → ι} {r h : ℝ} {D : Point 2 → Tensor} {k' : ℕ}
    {i' : ι} {τ' : Fin 3 × Fin 3 → ι}

def pole (h : ℝ) : Point 2 := (2*h) • axis (d := 2) 2

def reflectedPoint (r h : ℝ) (v : Point 2) : Point 2 :=
  pole h + r • (Motion.coord 2).loc v

/-- The reflected shell is integrated last. Its coefficient is unchanged
and its arguments and labels are reflected. -/
def cross (H : PointSource.Collection ι)
    (i : ι) (τ : Fin 3 × Fin 3 → ι) (A : Point 2 → Tensor) (k : ℕ) (t : ℝ)
    (ρ : ι → ι) (i' : ι) (τ' : Fin 3 × Fin 3 → ι) (D : Point 2 → Tensor) (k' : ℕ)
    (r h : ℝ) : ℝ :=
  integrate D k' r (fun a b v => atPoint H i τ A k t 0 ![ρ (τ' (a,b)), ρ i']
    ![reflectedPoint r h v, pole h])

theorem pole_norm (hh : 0 < h) : ‖pole h‖ = 2*h := by
  rw [pole, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [Visitor.axis_norm, mul_one]

theorem pole_ne (hr : 0 < r) {v : Point 2} (hv : v ∈ unitShell) :
    reflectedPoint r h v ≠ pole h := by
  rw [reflectedPoint, ne_eq, add_eq_left]
  have hz := (shell_bounds hr hv).1
  intro he
  have hu : ‖r • (Motion.coord 2).loc v‖ = ‖r • v‖ := by
    rw [← map_smul, LinearIsometry.norm_map]
  rw [he, norm_zero] at hu
  linarith

theorem reflectedPoint_lower (hh : 0 < h) (hr : 0 < r) {v : Point 2} (hv : v ∈ unitShell) :
    2*h - 2*r ≤ ‖reflectedPoint r h v‖ := by
  have hz := norm_sub_le (reflectedPoint r h v) (r • (Motion.coord 2).loc v)
  have hw : ‖r • (Motion.coord 2).loc v‖ = ‖r • v‖ := by
    rw [← map_smul, LinearIsometry.norm_map]
  rw [hw, show reflectedPoint r h v - r • (Motion.coord 2).loc v = pole h by
    rw [reflectedPoint, add_sub_cancel_right], pole_norm hh] at hz
  linarith [(shell_bounds hr hv).2]

theorem clear_reflection (ht : 0 < t) (hr : 0 < r) (hsep : t + r < h)
    {v : Point 2} (hv : v ∈ unitShell) (u : Point 2) (hu : u ∈ unitShell) :
    Function.Injective (Fin.cons ((0 : Point 2)+t • u) (Fin.cons 0
      ![reflectedPoint r h v, pole h])) := by
  have hp := pole_norm (show 0 < h by linarith)
  have hn := pole_ne (h := h) hr hv
  have hy : Function.Injective ![reflectedPoint r h v, pole h] := by
    intro a b he
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hn he).elim
    · exact (hn he.symm).elim
    · rfl
  apply clear_center ht hy _ u hu
  intro a
  fin_cases a
  · change 2*t < ‖reflectedPoint r h v‖
    exact lt_of_lt_of_le (by linarith) (reflectedPoint_lower (h := h) (by linarith) hr hv)
  · change 2*t < ‖pole h‖
    linarith

theorem form_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (X Y : Observable) : form ν s X Y = pairing ν 0 X (shift (twice s) (flip Y)) :=
  form_mixed ν s X Y

theorem reflect_atom (hρ : ∀ a j, (V (ρ a)).X j = flip ((V a).X j))
    (j : ℕ) (a b : Fin 3) (x : Site) :
    flip (atom V i' τ' j a b x) =
      atom V (ρ i') (ρ ∘ τ') j a b ((Motion.coord 2).index x) := by
  have he (σ : SpinConfiguration 2) :
      QFTInfra.LatticeMaximalCorrelation.translate x (σ ∘ axisReflection 2 0) =
        QFTInfra.LatticeMaximalCorrelation.translate ((Motion.coord 2).index x) σ ∘
          axisReflection 2 0 := by
    rw [← Motion.coord_index]
    funext y
    exact congrArg σ ((Motion.coord 2).index_add x y)
  funext σ
  simp only [atom, Function.comp_apply, hρ, flip, Pi.mul_apply, shift, he]

def mirrorSites (s : ℕ) (x : Site) : Fin 2 → Site :=
  ![twice s + (Motion.coord 2).index x, twice s]

theorem reflected_product (hρ : ∀ a j, (V (ρ a)).X j = flip ((V a).X j))
    (s j : ℕ) (a b : Fin 3) (x : Site) :
    shift (twice s) (flip (atom V i' τ' j a b x)) =
      spectators V ![ρ (τ' (a,b)), ρ i'] j (mirrorSites s x) := by
  rw [reflect_atom hρ, shift_atom]
  funext σ
  rw [Pi.mul_apply, spectators, boxWord, Fin.prod_univ_two]
  exact mul_comm _ _

theorem form_quadrature (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ a j, (V (ρ a)).X j = flip ((V a).X j)) (s j : ℕ) :
    form ν s (F V i τ A k t j) (F V i' τ' D k' r j) =
      quadrature D k' r (n j) (fun a b x =>
        pairing ν 0 (F V i τ A k t j)
          (spectators V ![ρ (τ' (a,b)), ρ i'] j (mirrorSites s x))) := by
  have hb := bounded V i τ A k t j
  have hc : IsBoundedObservable (shift (twice s) (flip (F V i τ A k t j))) :=
    (hb.reindex (axisReflection 2 0)).translate _
  rw [form_comm hν _ hb (bounded ..), form_pair, pairing_F hc]
  apply congrArg (quadrature D k' r (n j))
  funext a b x
  rw [← form_pair, form_comm hν _ (atom_bounded ..) hb, form_pair, reflected_product hρ]

theorem pole_limit {s : ℕ → ℕ}
    (hs : Tendsto (fun j => (mesh (n j)).val * s j) atTop (𝓝 h)) :
    Tendsto (fun j => position (mesh (n j)) (twice (s j))) atTop (𝓝 (pole h)) := by
  refine ((hs.const_mul 2).smul_const (axis (d := 2) 2)).congr' (.of_forall fun j => ?_)
  funext i
  by_cases hi : i = 2
  · subst i
    simp [position, twice, axis]
    ring
  · simp [position, twice, axis, hi]

theorem mirrorSites_limit (hn : Tendsto n atTop atTop) {s : ℕ → ℕ}
    (hs : Tendsto (fun j => (mesh (n j)).val * s j) atTop (𝓝 h))
    {v : ℕ → Point 2} {u : Point 2} (hv : Tendsto v atTop (𝓝 u)) (r : ℝ) :
    Tendsto (fun j => position (mesh (n j)) ∘ mirrorSites (s j) (location r (n j) (v j)))
      atTop (𝓝 ![reflectedPoint r h u, pole h]) := by
  have he : Tendsto (fun j => position (mesh (n j)) (location r (n j) (v j)))
      atTop (𝓝 (r • u)) :=
    Stencil.tendsto_site (a := mesh ∘ n) (mesh_vanishing.comp hn)
      (tendsto_const_nhds.smul hv)
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · change Tendsto (fun j => position (mesh (n j))
      (twice (s j) + (Motion.coord 2).index (location r (n j) (v j))))
        atTop (𝓝 (reflectedPoint r h u))
    simp only [shifted_position, Motion.location]
    rw [reflectedPoint, ← map_smul]
    exact (pole_limit hs).add (((Motion.coord 2).loc.continuous.tendsto _).comp he)
  · exact pole_limit hs

theorem cross_limit (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (hJ : PointSource.Joint ν V H)
    (hρ : ∀ a j, (V (ρ a)).X j = flip ((V a).X j))
    (ht : 0 < t) (hA : ContinuousOn A unitShell) (k : ℕ) (i : ι) (τ : Fin 3 × Fin 3 → ι)
    (hr : 0 < r) (hD : ContinuousOn D unitShell) (k' : ℕ) (i' : ι) (τ' : Fin 3 × Fin 3 → ι)
    (hsep : t + r < h) {β : ℕ → ℕ} (hβ : Tendsto β atTop atTop) {s : ℕ → ℕ}
    (hs : Tendsto (fun j => (mesh (n (β j))).val * s j) atTop (𝓝 h)) :
    Tendsto (fun j => form ν (s j) (F V i τ A k t (β j)) (F V i' τ' D k' r (β j)))
      atTop (𝓝 (cross H i τ A k t ρ i' τ' D k' r h)) := by
  simp_rw [form_quadrature hν hρ]
  refine quadrature_limit (hn.comp hβ) hr hD k' ?_
  intro γ hγ w u _ hu hw a b
  have hφ := hβ.comp hγ
  have hz : Tendsto (fun j => position (mesh (n ((β ∘ γ) j))) (0 : Site))
      atTop (𝓝 0) := by
    have he (j) : position (mesh (n ((β ∘ γ) j))) 0 = 0 := by ext d; simp [position]
    simp only [he, tendsto_const_nhds]
  exact center_limit hn hJ ht hA k i τ ![ρ (τ' (a,b)), ρ i'] hφ
    (z := fun _ => 0) hz
    (mirrorSites_limit (hn.comp hφ) (s := s ∘ γ) (hs.comp hγ) hw r)
    (clear_reflection ht hr hsep hu)

theorem cross_symm (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (hJ : PointSource.Joint ν V H)
    (hρ : ∀ a j, (V (ρ a)).X j = flip ((V a).X j))
    (ht : 0 < t) (hA : ContinuousOn A unitShell) (k : ℕ) (i : ι) (τ : Fin 3 × Fin 3 → ι)
    (hr : 0 < r) (hD : ContinuousOn D unitShell) (k' : ℕ) (i' : ι) (τ' : Fin 3 × Fin 3 → ι)
    (hsep : t + r < h) :
    cross H i τ A k t ρ i' τ' D k' r h = cross H i' τ' D k' r ρ i τ A k t h := by
  let s := fun j => ⌊h * n j⌋₊
  have hs := PointSource.fraction_limit hn (show 0 < h by linarith)
  have h₁ := cross_limit hν hn hJ hρ ht hA k i τ hr hD k' i' τ' hsep
    (β := id) tendsto_id (s := s) hs
  have h₂ := cross_limit hν hn hJ hρ hr hD k' i' τ' ht hA k i τ
    (show r + t < h by linarith) (β := id) tendsto_id (s := s) hs
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    (.of_forall fun j => form_comm hν (s j) (bounded ..) (bounded ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux
end
