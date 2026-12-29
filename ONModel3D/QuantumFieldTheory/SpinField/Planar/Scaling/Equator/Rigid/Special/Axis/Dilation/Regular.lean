module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Constant
public import UniqueCFT.Conformal.Cap.Antiunitary
public import UniqueCFT.Conformal.Cap.Unitary
public import UniqueCFT.Conformal.Cap.WedgeRay
public import UniqueCFT.Analysis.Modular.Logarithm.Domain
import Mathlib.Tactic.Linarith

/-! Heated local vectors have a finite first logarithmic moment on every
wedge, on every sufficiently long double cone and on every constant cone.
The vectors need not be localized in the region in question. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Geometry.Sector UniqueCFT.Geometry.RayCut UniqueCFT.Entropy.Sector
open UniqueCFT.Geometry.Cone (vertical)
open UniqueCFT.Modular UniqueCFT.Modular.Logarithm
open UniqueCFT.Modular.Inclusion (Ground Kinematics StandardAt mirror)
open UniqueCFT.Modular.Table (translation)
open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ a s : ℝ} {x : E}
    {M N : VonNeumannAlgebra E} {O : Set Point}

/-- The double cone with its lower tip at the origin. -/
theorem mem_vertical (ha : 0 < a) (p : Point) :
    p ∈ cone (vertical a) ↔ ‖position p‖ < time p ∧ ‖position p‖ < a - time p := by
  have he := Transfer.diamond_image (a := 0) (b := a) (by simpa using ha)
  rw [zero_add] at he
  have hs : shifted (ofSpaceTime 0 0 0) (cone (vertical a)) = cone (vertical a) := by
    ext q
    change q + ofSpaceTime 0 0 0 ∈ cone (vertical a) ↔ q ∈ cone (vertical a)
    rw [show ofSpaceTime 0 0 0 = 0 by ext <;> simp [ofSpaceTime], add_zero]
  rw [hs] at he
  rw [← he]
  obtain ⟨X,rfl⟩ := Margin.wedgeCoordinates.surjective p
  have ht : time (Margin.wedgeCoordinates X) = X 0 := by
    simp [Margin.wedgeCoordinates_apply, time, ofSpaceTime]
  have hn : ‖position (Margin.wedgeCoordinates X)‖ = ‖Projection.Inversion.plane X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change _ = ‖X 1‖^2 + ‖X 2‖^2
    simp [Margin.wedgeCoordinates_apply, position, ofSpaceTime, Real.norm_eq_abs, sq_abs]
    ring
  rw [ht, hn]
  constructor
  · rintro ⟨Y,hY,h⟩
    rw [← Margin.wedgeCoordinates.injective h]
    simpa [Transfer.diamond] using hY
  · intro h
    exact ⟨X, by simpa [Transfer.diamond] using h, rfl⟩

namespace Space

variable (S : Space G T R)

include S

/-- A translate with room for the double cone gives an open set of admissible translations. -/
theorem fits (q : Point)
    (h : ∀ p : Point, |p.1-q.1| < ρ+1 → |p.2.1-q.2.1| < ρ+1 → |p.2.2-q.2.2| < ρ+1 → p ∈ O) :
    Fits T (G.net.alg (core ρ)) (G.net.alg O) := by
  refine ⟨q, ?_⟩
  filter_upwards [Metric.ball_mem_nhds q one_pos] with y hy
  rw [UniqueCFT.Modular.Table.translate_eq S.covariant]
  apply G.net.mono
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := core_bound hp
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq,
    Real.dist_eq, Real.dist_eq] at hy
  have ht (u v w : ℝ) (hu : |u| < ρ) (hv : |v-w| < 1) : |u+v-w| < ρ+1 := by
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans_lt (add_lt_add hu hv)
  exact h _ (ht _ _ _ h₁ hy.1) (ht _ _ _ h₂ hy.2.1) (ht _ _ _ h₃ hy.2.2)

/-- The commutant of a region inside a wedge has room as well. -/
theorem fits_dual (hO : IsOpen O) (h : ∀ p ∈ O, -s < p.1 ∧ a < p.2.2) :
    Fits T (G.net.alg (core ρ)) (G.net.alg O).commutant := by
  let W : Set Point := {p | p.1 < -s ∧ p.2.2 < a}
  have hW : IsOpen W := by
    have h₁ : Continuous fun p : Point => p.1 := by fun_prop
    have h₂ : Continuous fun p : Point => p.2.2 := by fun_prop
    exact (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)
  have hf : Fits T (G.net.alg (core ρ)) (G.net.alg W) := by
    refine S.fits (-s-ρ-1,0,a-ρ-1) (fun p h₁ _ h₃ => ?_)
    rw [abs_lt] at h₁ h₃
    exact ⟨by linarith [h₁.2], by linarith [h₃.2]⟩
  refine hf.mono le_rfl (G.locality O W hO hW fun p hp r hr => ?_)
  obtain ⟨h₁,h₂⟩ := h p hp
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [hr.1]) (by linarith [hr.2])) (sq_nonneg _)

omit S in
theorem regular_of_domain (hn : StandardAt M G.vacuum)
    (hx : x ∈ (group (standard hn.1 hn.2)).generatorDomain) : Regular G.vacuum x M :=
  ⟨hn, integrable_gap_of_derivative (S := standard hn.1 hn.2)
    (hasDerivAt_energy (group (standard hn.1 hn.2)) hx)⟩

theorem probe_domain (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x)
    (hi : Fits T (G.net.alg (core ρ)) M) (ho : Fits T (G.net.alg (core ρ)) M.commutant)
    (hn : StandardAt M G.vacuum) : x ∈ (group (standard hn.1 hn.2)).generatorDomain := by
  obtain ⟨A,hA,rfl⟩ := hx
  exact hi.heat_mem S hn.1 hn.2 ho hA hτ

theorem probe_regular (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x)
    (hi : Fits T (G.net.alg (core ρ)) M) (ho : Fits T (G.net.alg (core ρ)) M.commutant)
    (hn : StandardAt M G.vacuum) : Regular G.vacuum x M :=
  regular_of_domain hn (S.probe_domain hτ hx hi ho hn)

/-- The null origins of the wedge may be moved by translations. -/
def shift : Vacuum.Shift G where
  op s := translation T (-s,0,0)
  vacuum s := S.fixed _
  image s V _ := by
    rw [UniqueCFT.Modular.Table.translate_eq S.covariant]
    congr 1
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      change q + (-s,0,0) + (s,0,0) ∈ V
      convert hq using 1
      ext <;> simp
    · intro hp
      exact ⟨p + (s,0,0), hp, by ext <;> simp⟩

theorem wedge_fits (s : ℝ) : Fits T (G.net.alg (core ρ)) (G.net.alg (wedge s 0 0)) := by
  refine S.fits (ρ+1-s,0,ρ+1) (fun p h₁ _ h₃ => ?_)
  rw [wedge_zero]
  rw [abs_lt] at h₁ h₃
  exact ⟨by linarith [h₁.1], by linarith [h₃.1]⟩

theorem wedge_dual (s : ℝ) :
    Fits T (G.net.alg (core ρ)) (G.net.alg (wedge s 0 0)).commutant := by
  refine S.fits_dual (s := s) (a := 0) (UniqueCFT.Cap.wedge_open s 0 0) (fun p hp => ?_)
  rwa [wedge_zero] at hp

theorem wedge_standard (s : ℝ) : StandardAt (G.net.alg (wedge s 0 0)) G.vacuum := by
  rw [← S.shift.base s]
  exact G.base.transport (S.shift.vacuum s) rfl

theorem probe_wedge (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (s : ℝ) :
    Regular G.vacuum x (G.net.alg (wedge s 0 0)) :=
  S.probe_regular hτ hx (S.wedge_fits s) (S.wedge_dual s) (S.wedge_standard s)

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
