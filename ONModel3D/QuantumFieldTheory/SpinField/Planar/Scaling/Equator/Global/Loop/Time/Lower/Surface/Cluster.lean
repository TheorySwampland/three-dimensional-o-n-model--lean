module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.Linarith

/-! A weak limit of translates is central and detects every spatially invariant vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane time position develop plane_develop isOpen_develop)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Apart)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Modular.Table (translation)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {T : Translation H}
    {U V : Set Point} {A B : VonNeumannAlgebra H}
open Filter Metric
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open scoped Topology

variable {Ω x : H} {L : ℝ} {l : Ultrafilter ℕ}

theorem weak_commute {Z : ℕ → H →L[ℂ] H} (h : ∀ i, ‖Z i‖ ≤ L)
    (ha : ∀ᶠ i in l, Z i ∈ A.commutant) :
    Light.Edge.weak l Z h ∈ A.commutant := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro C hc
  ext y
  refine ext_inner_left ℂ fun v => ?_
  change inner ℂ v (C (Light.Edge.weak l Z h y)) =
    inner ℂ v (Light.Edge.weak l Z h (C y))
  rw [← C.adjoint_inner_left]
  have ha' := Light.Edge.weak_inner l Z h (C.adjoint v) y
  apply tendsto_nhds_unique ha'
  refine (Light.Edge.weak_inner l Z h v (C y)).congr' ?_
  filter_upwards [ha] with i hi
  rw [C.adjoint_inner_left]
  exact congrArg (fun T : H →L[ℂ] H => inner ℂ v (T y))
    (VonNeumannAlgebra.mem_commutant_iff.mp hi C hc).symm

theorem weak_global {Z : ℕ → H →L[ℂ] H} (h : ∀ i, ‖Z i‖ ≤ L)
    (hM : Generated M) (ha : ∀ z : ℂ, ∀ᶠ i in l, Z i ∈ (M (ball z 1)).commutant) :
    Light.Edge.weak l Z h ∈ (M univ).commutant := by
  let C := Light.Edge.weak l Z h
  have he : M univ ≤ Planar.dual {C} := by
    apply hM.generate _ _ isOpen_univ
    intro z _
    refine ⟨ball z 1,isOpen_ball,mem_ball_self one_pos,?_⟩
    have hc : C ∈ (M (ball z 1)).commutant := weak_commute h (ha z)
    intro y hy
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    intro X hx
    obtain rfl := mem_singleton_iff.mp hx
    exact ⟨(VonNeumannAlgebra.mem_commutant_iff.mp hc y hy).symm,
      (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hc) y hy).symm⟩
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun y hy => ?_
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (he hy) C (mem_singleton C)).1.symm

theorem eventual_move (hl : (l : Filter ℕ) ≤ atTop) (z : ℂ) :
    ∀ᶠ n : ℕ in l, Disjoint (ball (n:ℂ) 1) (ball z 1) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (‖z‖+2)
    |>.filter_mono hl] with n hn
  apply disjoint_left.mpr
  intro x hx hy
  have h := (dist_triangle (n : ℂ) x z).trans_lt
    (add_lt_add (by rw [dist_comm]; exact mem_ball.mp hx) (mem_ball.mp hy))
  have he := dist_triangle (n : ℂ) z 0
  rw [dist_zero_right,dist_zero_right,Complex.norm_natCast] at he
  linarith only [h,he,hn]

theorem moving (hT : Spatial T M)
    {X : H →L[ℂ] H} (hX : X ∈ M (ball 0 1)) (y : ℂ) :
    (translation T (plane y)).conjStarAlgEquiv X ∈ M (ball y 1) := by
  have he : (· + y) ⁻¹' (ball y 1) = ball (0:ℂ) 1 := by
    ext z
    simp only [mem_preimage,mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero]
  rw [← hT y _ isOpen_ball,he,mem_conjugate,StarAlgEquiv.symm_apply_apply]
  exact hX

theorem fixed_inner (hl : (l : Filter ℕ) ≤ atTop)
    (hM : Generated M) (hT : Spatial T M)
    (ha : ∀ {D E : Set ℂ}, IsOpen D → Disjoint E D → Apart (M E) (M D))
    (hi : ∀ a ∈ (M univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hv : ∀ p, T.op p Ω = Ω) (hx : ∀ y, T.op (plane y) x = x)
    (ho : inner ℂ x Ω = 0)
    {X : H →L[ℂ] H} (hX : X ∈ M (ball 0 1)) :
    inner ℂ x (X Ω) = 0 := by
  let u (n : ℕ) := translation T (plane (n:ℂ))
  let Z (n : ℕ) := (u n).conjStarAlgEquiv X
  have hn : ∀ n, ‖Z n‖ ≤ ‖X‖ := fun n => (StarAlgEquiv.norm_map (u n).conjStarAlgEquiv X).le
  have hZ : ∀ z : ℂ, ∀ᶠ n in l, Z n ∈ (M (ball z 1)).commutant :=
    fun z => (eventual_move hl z).mono fun n hd => ha isOpen_ball hd (moving hT hX _)
  obtain ⟨c,hc⟩ := hi _ (weak_global hn hM hZ)
  have hlim := Light.Edge.weak_inner l Z hn x Ω
  rw [hc,smul_apply,one_apply_eq_self,inner_smul_right,ho,mul_zero]
    at hlim
  apply tendsto_nhds_unique (f := fun n => inner ℂ x (Z n Ω)) _ hlim
  refine tendsto_const_nhds.congr fun n => ?_
  have h₁ : u n x = x := hx _
  have h₂ : (u n).symm Ω = Ω := (u n).symm_apply_eq.mpr (hv _).symm
  unfold Z
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,h₂,← (u n).inner_map_map x,h₁]

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
