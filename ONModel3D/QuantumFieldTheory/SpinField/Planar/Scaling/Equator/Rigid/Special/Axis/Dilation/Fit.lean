module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Tube
public import UniqueCFT.Conformal.Domain.JointAlgebra
public import UniqueCFT.Conformal.Domain.HeatTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local vectors of a physical vacuum after a positive heat time. If open
sets of translations carry a local algebra into another algebra and into its
commutant, then the heated vectors have exponential modular tails there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open UniqueCFT.Modular.Table (translation)
open Complex Set Filter
open scoped Topology Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E}
    {M N : VonNeumannAlgebra E} {A : E →L[ℂ] E}

/-- An open set of translations puts the algebra M inside N. -/
def Fits (T : Translation E) (M N : VonNeumannAlgebra E) : Prop :=
  ∃ x : Point, ∀ᶠ y in 𝓝 x, conjugate (translation T y) M ≤ N

namespace Fits

theorem mono {M' N' : VonNeumannAlgebra E} (h : Fits T M N) (hm : M' ≤ M) (hn : N ≤ N') :
    Fits T M' N' := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.mono fun y hy => ((conjugate_mono _ hm).trans hy).trans hn⟩

private theorem box (h : Fits T M N) :
    ∃ a b c d : ℝ, 0 < d ∧ ∀ r s t : ℝ, |r-a| < d → |s-b| < d → |t-c| < d →
      conjugate (translation T (Axes.point r s t)) M ≤ N := by
  obtain ⟨_, hx⟩ := h
  exact Axes.box hx

theorem pair (hv : ∀ p, T.op p G.vacuum = G.vacuum) (y : Point)
    (h : conjugate (translation T y) M ≤ N) (ha : A ∈ M) :
    (T.op y (A G.vacuum), T.op y (star A G.vacuum)) ∈ vacuumPairs N G.vacuum := by
  let V := translation T y
  have hs : V.symm G.vacuum = G.vacuum := by
    apply V.injective
    rw [V.apply_symm_apply]
    exact (hv y).symm
  refine ⟨V.conjStarAlgEquiv A, h ?_, ?_⟩
  · rw [mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact ha
  · have hstar : V.conjStarAlgEquiv (star A) = star (V.conjStarAlgEquiv A) :=
      V.conjStarAlgEquiv.map_star' A
    rw [← hstar]
    change _ = (V (A (V.symm G.vacuum)), V (star A (V.symm G.vacuum)))
    rw [hs]
    rfl

private theorem interval {p z d r L : ℝ} (hr : 0 < r) (hd : d ≤ r) (hL : |p| + |z| + r + 1 ≤ L) :
    ∃ J : Interval d L, ∀ x ∈ Ioo J.left J.right, |x+z-p| < r := by
  have hl : |p-z-r| + 1 ≤ L := by
    have h := abs_sub (p-z) r
    rw [abs_of_pos hr] at h
    linarith [abs_sub p z]
  have hu : |p-z+r| + 1 ≤ L := by
    have h := abs_add_le (p-z) r
    rw [abs_of_pos hr] at h
    linarith [abs_sub p z]
  refine ⟨⟨p-z-r, p-z+r, by linarith, hl, hu⟩, ?_⟩
  intro x hx
  change p-z-r < x ∧ x < p-z+r at hx
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

variable (S : Space G T R)

private theorem edge (h : Fits T M N) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ d L : ℝ, d ≤ δ → K ≤ L → ∀ A ∈ M, ∀ z : ℝ, |z| ≤ 1 →
      EdgeBox (vacuumPairs N G.vacuum) (S.tube.orbit (A G.vacuum) z)
        (S.tube.orbit (star A G.vacuum) z) d L := by
  obtain ⟨p, q, u, r, hr, hb⟩ := h.box
  refine ⟨r, |p|+|q|+|u|+1+r+1, hr, by positivity, ?_⟩
  intro d L hd hL A ha z hz
  obtain ⟨J, hj⟩ := interval (p := p) (z := z) (L := L) hr hd
    (by linarith [abs_nonneg q, abs_nonneg u])
  obtain ⟨K, hk⟩ := interval (p := q) (z := z) (L := L) hr hd
    (by linarith [abs_nonneg p, abs_nonneg u])
  obtain ⟨I, hi⟩ := interval (p := u) (z := z) (L := L) hr hd
    (by linarith [abs_nonneg p, abs_nonneg q])
  refine ⟨J, K, I, ?_⟩
  intro x hx y hy t ht
  rw [S.orbit_real, S.orbit_real]
  exact pair S.fixed _ (hb _ _ _ (hj x hx) (hk y hy) (hi t ht)) ha

/-- Uniform real boxes on both sides of the algebra. -/
theorem double_edge (h : Fits T M N) (h' : Fits T M N.commutant) :
    ∃ d L : ℝ, 0 < d ∧ 0 < L ∧ ∀ A ∈ M, ∀ z : ℝ, |z| ≤ 1 →
      EdgeBox (vacuumPairs N G.vacuum) (S.tube.orbit (A G.vacuum) z)
          (S.tube.orbit (star A G.vacuum) z) d L ∧
        EdgeBox (vacuumPairs N.commutant G.vacuum) (S.tube.orbit (A G.vacuum) z)
          (S.tube.orbit (star A G.vacuum) z) d L := by
  obtain ⟨d, L, hd, hL, halg⟩ := edge S h
  obtain ⟨d', L', hd', _, hcom⟩ := edge S h'
  refine ⟨min d d', max L L', lt_min hd hd', hL.trans_le (le_max_left _ _), ?_⟩
  intro A ha z hz
  exact ⟨halg _ _ (min_le_left _ _) (le_max_left _ _) A ha z hz,
    hcom _ _ (min_le_right _ _) (le_max_right _ _) A ha z hz⟩

theorem realBoxes {V : LocalAlgebra G.vacuum} {A : ℕ → E →L[ℂ] E}
    (h : Fits T M V.algebra) (h' : Fits T M V.algebra.commutant) (ha : ∀ j, A j ∈ M) :
    V.RealBoxes S.tube A := by
  obtain ⟨d, L, hd, hL, hbox⟩ := double_edge S h h'
  exact ⟨d, L, hd, hL, .of_forall fun j => hbox (A j) (ha j) 0 (by norm_num)⟩

variable (k : Cyclic N G.vacuum) (k' : Cyclic N.commutant G.vacuum)

/-- The same positive exponent constant works at every heat time up to one. -/
theorem heat_tail (h : Fits T M N) (h' : Fits T M N.commutant) :
    ∃ c : ℝ, 0 < c ∧ ∀ A ∈ M,
      HeatTail (localResolution k k' (automorphism k k')) S.heat (A G.vacuum)
        (max ‖A G.vacuum‖ ‖star A G.vacuum‖) c := by
  obtain ⟨d,L,hd,hL,hbox⟩ := double_edge S h h'
  let Q := localSplit k k' (automorphism k k')
  have hm : EdgeBound Q.minus (vacuumPairs N G.vacuum) := local_edge k k'
  have hp : EdgeBound Q.plus (vacuumPairs N.commutant G.vacuum) := commutant_edge k k'
  refine ⟨π * (intervalRate d L)^3, mul_pos Real.pi_pos (pow_pos (intervalRate_pos hd hL) _), ?_⟩
  intro A ha n t ht
  have he := hbox A ha 0 (by norm_num)
  let B := max ‖A G.vacuum‖ ‖star A G.vacuum‖
  have hs₁ := S.tube.bounded (show ‖A G.vacuum‖ ≤ B from le_max_left _ _) 0
  have hs₂ := S.tube.bounded (show ‖star A G.vacuum‖ ≤ B from le_max_right _ _) 0
  have hpos := hp.tube Q.plus_bound hs₁ hs₂ he.2 hd hL ht.1 ht.2 n
  have hneg := hm.tube Q.minus_bound hs₁ hs₂ he.1 hd hL ht.1 ht.2 n
  rw [Tube.orbit, S.tube.diagonal t ht.1 ht.2, one_mul, one_mul, (along T unit).zero,
    one_apply_eq_self] at hpos hneg
  rw [Q.high_eq]
  exact (norm_add_le _ _).trans ((add_le_add hpos hneg).trans_eq (by unfold B; ring))

/-- Heated local vectors lie in the domain of every modular generator with room on both sides. -/
theorem heat_mem (h : Fits T M N) (h' : Fits T M N.commutant) (ha : A ∈ M)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    S.heat.T t (A G.vacuum) ∈ (group (standard k k')).generatorDomain := by
  obtain ⟨_,hc,hb⟩ := heat_tail S k k' h h'
  have hm := ((hb A ha).fixed ((norm_nonneg _).trans (le_max_left _ _)) hc ht).graph.1
  exact mem_generatorDomain_of_hasDerivAt _ hm

end Fits
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
