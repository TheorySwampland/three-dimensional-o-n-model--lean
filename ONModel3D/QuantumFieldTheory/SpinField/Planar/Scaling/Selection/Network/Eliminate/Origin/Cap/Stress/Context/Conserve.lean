module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Conservation of the stress beside an arbitrary input. The divergence of
the tables of small scales has a small price, and a summation by parts moves
it onto the test function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ}

/-- The backward difference quotient of a test function. -/
def quotient (φ : Point 2 → ℝ) (i : Fin 3) (r : ℝ) (y : Point 2) : ℝ := r⁻¹ * (φ (y - r • axis i) - φ y)

theorem quotient_bound {φ : Point 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i (r : ℝ), 0 < r → ∀ y, |quotient φ i r y| ≤ D := by
  obtain ⟨D,hD⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ⟨D,D.coe_nonneg,fun i r hr y => ?_⟩
  have h := hD.dist_le_mul (y - r • axis i) y
  rw [Real.dist_eq,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,axis,Pi.norm_single,norm_one,mul_one,
    Real.norm_of_nonneg hr.le] at h
  rw [quotient,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_comm r]
  exact h

theorem quotient_limit {φ : Point 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) (y : Point 2) :
    Tendsto (fun r => quotient φ i r y) (𝓝[>] 0) (𝓝 (-fderiv ℝ φ y (axis i))) := by
  have h₁ : HasDerivAt (fun r : ℝ => φ (y - r • axis i)) (fderiv ℝ φ y (-axis i)) 0 := by
    have hd : HasFDerivAt φ (fderiv ℝ φ y) (y - (0:ℝ) • axis i) := by
      rw [zero_smul,sub_zero]
      exact (hφ.differentiable (by simp) y).hasFDerivAt
    have hc : HasDerivAt (fun r : ℝ => y - r • (axis i : Point 2)) (-axis i) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const (axis i : Point 2)).const_sub y
      rwa [one_smul] at this
    exact hd.comp_hasDerivAt 0 hc
  have h₂ := h₁.tendsto_slope_zero_right
  rw [map_neg] at h₂
  refine h₂.congr fun r => ?_
  rw [zero_add,zero_smul,sub_zero,smul_eq_mul]
  rfl

/-- A common radius for a compact set of separate configurations. -/
theorem apart_compact {L : Set (Config 2 n)} (hL : IsCompact L) (h : ∀ x ∈ L, Free₀ R₀ x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ L, (∀ i j, i ≠ j → 10*(ρ+ρ) < dist (x i) (x j)) ∧ ∀ i, 10*(R₀+ρ) < ‖x i‖ := by
  refine hL.induction_on (p := fun L => ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ L,
    (∀ i j, i ≠ j → 10*(ρ+ρ) < dist (x i) (x j)) ∧ ∀ i, 10*(R₀+ρ) < ‖x i‖) ⟨1,one_pos,fun _ h => h.elim⟩
    (fun _ _ hs ⟨ρ,hρ,h⟩ => ⟨ρ,hρ,fun x hx => h x (hs hx)⟩) ?_ fun x hx => ?_
  · rintro A B ⟨ρ,hρ,h₁⟩ ⟨ρ',hρ',h₂⟩
    refine ⟨min ρ ρ',lt_min hρ hρ',fun x hx => ?_⟩
    have h₃ := min_le_left ρ ρ'
    have h₄ := min_le_right ρ ρ'
    rcases hx with hx | hx
    · exact ⟨fun i j hij => lt_of_le_of_lt (by linarith only [h₃]) ((h₁ x hx).1 i j hij),
        fun i => lt_of_le_of_lt (by linarith only [h₃]) ((h₁ x hx).2 i)⟩
    · exact ⟨fun i j hij => lt_of_le_of_lt (by linarith only [h₄]) ((h₂ x hx).1 i j hij),
        fun i => lt_of_le_of_lt (by linarith only [h₄]) ((h₂ x hx).2 i)⟩
  · obtain ⟨ρ,hρ,h₁,h₂⟩ := exists_apart (h x hx).1 (h x hx).2
    refine ⟨{y | (∀ i j, i ≠ j → 10*(ρ+ρ) < dist (y i) (y j)) ∧ ∀ i, 10*(R₀+ρ) < ‖y i‖},
      mem_nhdsWithin_of_mem_nhds ?_,ρ,hρ,fun y hy => hy⟩
    have h₃ : ∀ᶠ y : Config 2 n in 𝓝 x, ∀ i j, i ≠ j → 10*(ρ+ρ) < dist (y i) (y j) := by
      refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact .of_forall fun _ hne => (hne hij).elim
      have hc : Continuous fun y : Config 2 n => dist (y i) (y j) := by fun_prop
      exact (hc.continuousAt.eventually_const_lt (h₁ i j hij)).mono fun _ h _ => h
    have h₄ : ∀ᶠ y : Config 2 n in 𝓝 x, ∀ i, 10*(R₀+ρ) < ‖y i‖ := by
      refine Filter.eventually_all.mpr fun i => ?_
      have hc : Continuous fun y : Config 2 n => ‖y i‖ := by fun_prop
      exact hc.continuousAt.eventually_const_lt (h₂ i)
    filter_upwards [h₃,h₄] with y h₅ h₆ using ⟨h₅,h₆⟩

theorem array_cons (e : ℝ) (e' : Fin n → ℝ) (j : Mark) (μ : Fin n → Mark) (y : Point 2) (x : Config 2 n) :
    array Δ W (Fin.cons e e') (Fin.cons j μ) (Fin.cons y x) = place y (seed Δ W e j) * array Δ W e' μ x := by
  unfold array
  rw [Fin.prod_univ_succ]
  rfl

variable {hν : IsFreeBoundaryState betaChi ν} (S : Scene hν s T W κ M δ m X U K Λ)

include S

/-- A moving table beside fixed ones. -/
theorem Scene.place_continuousAt {P G : Table} {A B : Set (Point 2)} {y : Point 2} (hP : P ∈ Clean A)
    (hG : G ∈ Clean B) (hd : Disjoint ((fun x => x + y) '' A) B) (hA : (fun x => x + y) '' A ⊆ beyond R₀)
    (hB : B ⊆ beyond R₀) : ContinuousAt (fun z => Λ (place z P * G)) y := by
  have h₁ : Converges (𝓝 y) (fun z => place z P) (place y P) ((fun x => x + y) '' A) := by
    refine (Converges.const (l := 𝓝 y) hP).push (f := fun z x => x + z) (u := fun _ _ => 1) (u₀ := fun _ => 1)
      (fun x₀ _ x hx => ⟨hx.add tendsto_id,tendsto_const_nhds⟩) (add_left_injective y).injOn
  have h₂ := h₁.mul (Converges.const (l := 𝓝 y) hG) hd
  exact S.carrier.tendsto S.raw S.probe S.measured S.cluster S.scales s S.dimension h₂ (Set.union_subset hA hB)

/-- The table of several small marks and its points. -/
theorem Scene.array_clean {μ : Fin n → Mark} {x : Config 2 n} {ρ : ℝ} {e : Fin n → ℝ}
    (hsep : ∀ i j, i ≠ j → 10*(ρ+ρ) < dist (x i) (x j)) (hρ : 0 < ρ) (he : ∀ k, 0 < e k ∧ 2*e k < ρ) :
    array Δ W e μ x ∈ Clean (⋃ k, ball (x k) ρ) := by
  obtain ⟨A,_,hseed⟩ := seed_price S.raw S.probe S.cluster S.templates hρ
  refine clean_prod (fun k => clean_mono ?_ (clean_place (x k) (hseed (e k) (he k).1 (he k).2 (μ k)).1)) fun i j hij => ?_
  · rintro _ ⟨z,hz,rfl⟩
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    exact mem_ball_zero_iff.mp hz
  · exact ball_disjoint_ball (by linarith only [hsep i j hij,hρ])

/-- One more mark moves continuously. -/
theorem Scene.head_continuousAt {μ : Fin n → Mark} {x : Config 2 n} {ρ : ℝ} {y : Point 2} {j : Mark} {e : ℝ}
    {e' : Fin n → ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i j : Fin (n+1), i ≠ j → 10*(ρ+ρ) < dist ((Fin.cons y x : Config 2 (n+1)) i) ((Fin.cons y x : Config 2 (n+1)) j))
    (hfar : ∀ i, 10*(R₀+ρ) < ‖(Fin.cons y x : Config 2 (n+1)) i‖) (he : 0 < e ∧ 2*e < ρ)
    (he' : ∀ k, 0 < e' k ∧ 2*e' k < ρ) :
    ContinuousAt (fun z => Λ (array Δ W (Fin.cons e e') (Fin.cons j μ) (Fin.cons z x))) y := by
  obtain ⟨A,_,hseed⟩ := seed_price S.raw S.probe S.cluster S.templates hρ
  have hs₁ (k : Fin n) : 10*(ρ+ρ) < dist y (x k) := hsep 0 k.succ (Fin.succ_ne_zero k).symm
  have hs₂ (i j : Fin n) (hij : i ≠ j) : 10*(ρ+ρ) < dist (x i) (x j) :=
    hsep i.succ j.succ fun h => hij (Fin.succ_injective _ h)
  have hball (z : Point 2) (hz : 10*(R₀+ρ) < ‖z‖) : ball z ρ ⊆ beyond R₀ := by
    intro w hw
    have h₁ : ‖z‖ ≤ ‖w‖ + dist w z := by
      rw [dist_eq_norm]
      calc
        ‖z‖ = ‖w - (w - z)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    rw [mem_ball] at hw
    change 10*R₀ < ‖w‖
    linarith only [h₁,hw,hz,hρ]
  have himage : (fun w => w + y) '' ball (0 : Point 2) ρ ⊆ ball y ρ := by
    rintro _ ⟨w,hw,rfl⟩
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    exact mem_ball_zero_iff.mp hw
  have h := S.place_continuousAt (y := y) (hseed e he.1 he.2 j).1 (S.array_clean (μ := μ) hs₂ hρ he')
    ((Set.disjoint_iUnion_right.mpr fun k => ball_disjoint_ball (by linarith only [hs₁ k,hρ])).mono_left himage)
    (himage.trans (hball y (hfar 0))) (Set.iUnion_subset fun k => hball (x k) (hfar k.succ))
  exact h.congr (.of_forall fun z => congrArg Λ (array_cons e e' j μ z x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
