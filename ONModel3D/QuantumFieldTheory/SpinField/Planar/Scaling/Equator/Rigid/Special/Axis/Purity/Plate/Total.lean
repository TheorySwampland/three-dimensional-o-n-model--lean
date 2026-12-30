module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Commutant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time
public import UniqueCFT.Entropy.WordTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The vectors read in slabs of arbitrarily small height and width are
dense. The space of common limits is kept by the readings of a small
rectangle, because heat tends to the identity, and the vacuum is cyclic for
these readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Recover
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

/-- The vectors read in slabs of height c and width q form a subspace. -/
def slab (c q : ℝ) : Submodule ℂ (Hilbert hν (nested_le U hW) ht) where
  carrier := {z | Slab hν hW ht c q z}
  zero_mem' := by
    have h := (slab_origin (hν := hν) (hW := hW) (ht := ht) (c := c) (q := q)).smul 0
    rwa [zero_smul] at h
  add_mem' h h' := h.add h'
  smul_mem' a _ h := h.smul a

/-- Limits of slab vectors of every positive height and every width above b. -/
def small (b : ℝ) : Submodule ℂ (Hilbert hν (nested_le U hW) ht) :=
  ⨅ (c : Set.Ioi (0:ℝ)) (q : Set.Ioi b), (slab hν hW ht c q).topologicalClosure

variable {hν hW ht} {b : ℝ} {z : Hilbert hν (nested_le U hW) ht}

theorem mem_small : z ∈ small hν hW ht b ↔
    ∀ c > 0, ∀ q > b, z ∈ (slab hν hW ht c q).topologicalClosure := by
  simp only [small,Submodule.mem_iInf,Subtype.forall,Set.mem_Ioi]

theorem small_closed : IsClosed (small hν hW ht b : Set (Hilbert hν (nested_le U hW) ht)) := by
  have he : (small hν hW ht b : Set (Hilbert hν (nested_le U hW) ht)) =
      ⋂ (c : Set.Ioi (0:ℝ)) (q : Set.Ioi b),
        ((slab hν hW ht c q).topologicalClosure : Set (Hilbert hν (nested_le U hW) ht)) := by
    simp only [small,Submodule.coe_iInf]
  rw [he]
  exact isClosed_iInter fun c => isClosed_iInter fun q => Submodule.isClosed_topologicalClosure _

variable {D : Set ℂ} {P : Patch} {X : operators Wave.Layer}

/-- A reading inside the width b keeps the common limits. -/
theorem small_observe (hb : 0 ≤ b) (hD : ∀ w ∈ D, |w.re| ≤ b ∧ |w.im| ≤ b)
    (hP : InRect (nested U W) t D P) (hX : Wave.On (nested U W) P X) (hz : z ∈ small hν hW ht b) :
    observe hν (nested_le U hW) ht X z ∈ small hν hW ht b := by
  refine mem_small.mpr fun c hc q hq => ?_
  let y := observe hν (nested_le U hW) ht X z
  let K := (slab hν hW ht c q).topologicalClosure
  let m := (b+q)/2
  have hbm : b < m := by unfold m; linarith only [hq]
  have hmq : m < q := by unfold m; linarith only [hq]
  have hwide : ∀ᶠ p : Index in nested U W, ∀ x ∈ P p.1 p.2.1, ∀ j : Fin 2,
      |(x j : ℝ)| ≤ m * Real.exp (t p.1) := by
    obtain ⟨u,v,huv,hp⟩ := hP
    filter_upwards [hp] with p hp x hx j
    have hs := hD _ (huv (hp x hx))
    have hE := Real.exp_pos (t p.1)
    have hr : |Real.exp (-(t p.1)) * (x j : ℝ)| ≤ b := by
      rw [samplePoint,Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul] at hs
      have h₀ : (UniqueCFT.Entropy.Sweep.embed x).re = x 0 := by simp [UniqueCFT.Entropy.Sweep.embed]
      have h₁ : (UniqueCFT.Entropy.Sweep.embed x).im = x 1 := by simp [UniqueCFT.Entropy.Sweep.embed]
      rw [h₀,h₁] at hs
      fin_cases j
      · exact hs.1
      · exact hs.2
    rw [abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_le_iff₀ hE,mul_comm] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right hbm.le hE.le)
  have hheat (s : ℝ) (hs : 0 < s) (hs' : s < c/2) :
      time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) y ∈ K := by
    let A := (time hν (nested_le U hW) ht ((s:ℂ)*Complex.I)).comp (observe hν (nested_le U hW) ht X)
    have hh := mem_small.mp hz (c/2) (half_pos hc) m hbm
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _ |>.preimage A.continuous) hh
    intro x hx
    exact Submodule.le_topologicalClosure _ (Slab.insert (c := c/2) (q := m) hs (half_pos hc).le
      (hb.trans hbm.le) (by linarith only [hs']) hmq hwide hP.framed hX hx)
  have hlim : Tendsto (fun s : ℝ => time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) y)
      (𝓝[>] 0) (𝓝 y) := by
    have h₀ : Tendsto (fun s : ℝ => (s:ℂ)*Complex.I) (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hc : Continuous fun s : ℝ => (s:ℂ)*Complex.I := by fun_prop
        exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using le_of_lt (Set.mem_Ioi.mp hs)
    have h := ((time_continuous hν (nested_le U hW) ht y) 0 (by simp)).tendsto.comp h₀
    rwa [time_zero,one_apply_eq_self] at h
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hc)] with s hs
  exact hheat s hs.1 hs.2

theorem small_total (hb : 0 ≤ b) (hD : ∀ w ∈ D, |w.re| ≤ b ∧ |w.im| ≤ b)
    (hc : Cyclic (localNet hν (nested_le U hW) ht D) (origin hν (nested_le U hW) ht)) :
    small hν hW ht b = ⊤ := by
  let N := small hν hW ht b
  have : CompleteSpace N := small_closed.completeSpace_coe
  let p := N.starProjection
  have hp : p ∈ (localNet hν (nested_le U hW) ht D).commutant := by
    refine (localNet_commutant hν (nested_le U hW) ht).mpr fun Q X hQ hX => ?_
    let T := observe hν (nested_le U hW) ht X
    refine ContinuousLinearMap.ext fun z => ?_
    change T (p z) = p (T z)
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := N)
      (small_observe hb hD hQ hX (N.starProjection_apply_mem z)) fun w hw => ?_).symm
    change ⟪T z - T (p z),w⟫_ℂ = 0
    rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      star_observe]
    exact N.starProjection_inner_eq_zero z _ (small_observe hb hD hQ (on_adjoint hX) hw)
  have h₀ : origin hν (nested_le U hW) ht ∈ N := mem_small.mpr fun c _ q _ =>
    Submodule.le_topologicalClosure _ slab_origin
  refine Submodule.eq_top_iff'.mpr fun z => ?_
  refine closure_minimal ?_ small_closed (hc z)
  rintro _ ⟨A,rfl⟩
  have hA := VonNeumannAlgebra.mem_commutant_iff.mp hp A.val A.property
  refine Submodule.starProjection_eq_self_iff.mp ?_
  have he := congrArg (fun T : _ →L[ℂ] _ => T (origin hν (nested_le U hW) ht)) hA
  change A.val (p (origin hν (nested_le U hW) ht)) = p (A.val (origin hν (nested_le U hW) ht)) at he
  rw [show p (origin hν (nested_le U hW) ht) = _ from Submodule.starProjection_eq_self_iff.mpr h₀] at he
  exact he.symm

/-- Slab vectors of any positive height and width are dense. -/
theorem slab_dense
    (hc : ∀ D, IsOpen D → D.Nonempty →
      Cyclic (localNet hν (nested_le U hW) ht D) (origin hν (nested_le U hW) ht))
    {c q : ℝ} (hc₀ : 0 < c) (hq : 0 < q) (z : Hilbert hν (nested_le U hW) ht) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, Slab hν hW ht c q x ∧ dist z x < ε := by
  have ht' := small_total (hW := hW) (D := Metric.ball 0 (q/2)) (half_pos hq).le (fun w hw => by
      have hn := (mem_ball_zero_iff.mp hw).le
      exact ⟨(Complex.abs_re_le_norm w).trans hn,(Complex.abs_im_le_norm w).trans hn⟩)
    (hc _ Metric.isOpen_ball ⟨0,Metric.mem_ball_self (half_pos hq)⟩)
  have hz : z ∈ small hν hW ht (q/2) := ht' ▸ Submodule.mem_top
  exact Metric.mem_closure_iff.mp (mem_small.mp hz c hc₀ q (half_lt_self hq)) ε hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate
end
