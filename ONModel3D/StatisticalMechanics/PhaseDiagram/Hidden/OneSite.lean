module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Coordinate
import ONModel3D.StatisticalMechanics.Recovery
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Single-site determination from the imaginary charged readings of
embedding/charge-axis.md, line 22. Matched powers of the planar variable
and its conjugate contribute only a continuous function of the projection. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open scoped ComplexConjugate
open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)
open Charge (Disc spinProj coord)
open Amplitude (axis)

variable {N : ℕ+} {i j : Fin N}

private theorem mirror_axis_other {k : Fin N} (hkj : k ≠ j) (s : Spin N) :
    (rotateSpin (Sign.mirror (axis j)) s).val k = s.val k := by
  change Sign.mirror (axis j) s.val k = _
  rw [Sign.mirror_apply]
  simp [axis, EuclideanSpace.single, hkj]

theorem spinProj_mirror_axis (i j : Fin N) (s : Spin N) :
    spinProj i j (rotateSpin (Sign.mirror (axis j)) s) = spinProj i j s := by
  apply Subtype.ext
  apply PiLp.ext
  intro k
  exact mirror_axis_other k.property.2 s

theorem coord_mirror_axis (hij : i ≠ j) (s : Spin N) :
    coord i j (rotateSpin (Sign.mirror (axis j)) s) = conj (coord i j s) := by
  have hj := Sign.height_mirror (axis j) s
  rw [Amplitude.height_axis, Amplitude.height_axis] at hj
  simp [coord, mirror_axis_other hij, hj]

private noncomputable def oneSiteTest (H : C(Disc i j, ℝ)) (p q : ℕ) (a : ℂ) :
    C(Spin N, ℝ) :=
  ⟨fun s => H (spinProj i j s) * (coord i j s ^ p * conj (coord i j s) ^ q * a).re,
    (H.continuous.comp (Charge.continuous_spinProj i j)).mul
      (Complex.continuous_re.comp (((Charge.continuous_coord i j).pow p |>.mul
        ((Complex.continuous_conj.comp (Charge.continuous_coord i j)).pow q)).mul_const a))⟩

private theorem oneSiteTest_one (i j : Fin N) :
    oneSiteTest (1 : C(Disc i j, ℝ)) 0 0 1 = 1 := by
  ext s
  simp [oneSiteTest]

private theorem oneSiteTest_mul (H K : C(Disc i j, ℝ)) (p q r t : ℕ) (a b : ℂ) :
    oneSiteTest H p q a * oneSiteTest K r t b = (1 / 2 : ℝ) •
      (oneSiteTest (H * K) (p + r) (q + t) (a * b) +
       oneSiteTest (H * K) (p + t) (q + r) (a * conj b)) := by
  ext s
  let z := coord i j s
  let u := z ^ p * conj z ^ q * a
  let v := z ^ r * conj z ^ t * b
  have hr : u.re * v.re = 1 / 2 * ((u * v).re + (u * conj v).re) := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hm : u * v = z ^ (p + r) * conj z ^ (q + t) * (a * b) := by
    simp only [u, v, pow_add]
    ac_rfl
  have hn : u * conj v = z ^ (p + t) * conj z ^ (q + r) * (a * conj b) := by
    simp only [u, v, map_mul, map_pow, starRingEnd_apply, star_star, pow_add]
    ac_rfl
  change H (spinProj i j s) * u.re * (K (spinProj i j s) * v.re) =
    1 / 2 * (H (spinProj i j s) * K (spinProj i j s) *
      (z ^ (p + r) * conj z ^ (q + t) * (a * b)).re +
      H (spinProj i j s) * K (spinProj i j s) * (z ^ (p + t) * conj z ^ (q + r) * (a * conj b)).re)
  rw [mul_mul_mul_comm, hr, hm, hn]
  ring

private theorem oneSiteTest_separates (i j : Fin N) (s t : Spin N) (hst : s ≠ t) :
    ∃ (H : C(Disc i j, ℝ)) (p q : ℕ) (a : ℂ), oneSiteTest H p q a s ≠ oneSiteTest H p q a t := by
  by_contra! h
  have hu : spinProj i j s = spinProj i j t := by
    let H : C(Disc i j, ℝ) := ⟨fun v => dist v (spinProj i j t), continuous_id.dist continuous_const⟩
    simpa [oneSiteTest, H] using h H 0 0 1
  have hz : coord i j s = coord i j t := by
    apply Complex.ext
    · simpa [oneSiteTest] using h 1 1 0 1
    · simpa [oneSiteTest, Complex.mul_re] using h 1 1 0 Complex.I
  apply hst
  apply Subtype.ext
  rw [← Charge.assemble_transverse_planar i j s.val, ← Charge.assemble_transverse_planar i j t.val]
  exact congrArg₂ (Charge.assemble i j) (congrArg Subtype.val hu) hz

private theorem oneSiteTest_reduce (hij : i ≠ j) {L : C(Spin N, ℝ) →L[ℝ] ℝ}
    (h : ∀ (H : C(Disc i j, ℝ)) (p : ℕ) (a : ℂ), L (oneSiteTest H p 0 a) = 0)
    (H : C(Disc i j, ℝ)) (p q : ℕ) (a : ℂ) : L (oneSiteTest H p q a) = 0 := by
  induction q generalizing p H with
  | zero => exact h H p a
  | succ q ih =>
    cases p with
    | zero =>
      have he : oneSiteTest H 0 (q + 1) a = oneSiteTest H (q + 1) 0 (conj a) := by
        ext s
        simp [oneSiteTest, ← map_pow, Complex.mul_re]
      rw [he, h]
    | succ p =>
      let K : C(Disc i j, ℝ) :=
        ⟨fun u => 1 - ‖u.val‖ ^ 2, continuous_const.sub (continuous_subtypeVal.norm.pow 2)⟩
      have he : oneSiteTest H (p + 1) (q + 1) a = oneSiteTest (H * K) p q a := by
        ext s
        let z := coord i j s
        have hz : z ^ (p + 1) * conj z ^ (q + 1) * a =
            (K (spinProj i j s) : ℂ) * (z ^ p * conj z ^ q * a) := by
          have hk : K (spinProj i j s) = ‖z‖ ^ 2 := (Charge.norm_coord_sq hij s).symm
          rw [hk, Complex.ofReal_pow, ← Complex.mul_conj', pow_succ, pow_succ]
          ac_rfl
        simp only [oneSiteTest, ContinuousMap.coe_mk, ContinuousMap.mul_apply]
        rw [hz, Complex.re_ofReal_mul, mul_assoc (H (spinProj i j s))]
      rw [he, ih]

private theorem oneSiteTest_ext (hij : i ≠ j) {L : C(Spin N, ℝ) →L[ℝ] ℝ}
    (h : ∀ (H : C(Disc i j, ℝ)) (p : ℕ) (a : ℂ), L (oneSiteTest H p 0 a) = 0) :
    L = 0 := by
  let A := Algebra.adjoin ℝ {f | ∃ (H : C(Disc i j, ℝ)) (p q : ℕ) (a : ℂ),
    f = oneSiteTest H p q a}
  have ha : A.SeparatesPoints := by
    intro s t hst
    obtain ⟨H,p,q,a,he⟩ := oneSiteTest_separates i j s t hst
    have hm : oneSiteTest H p q a ∈ A := Algebra.subset_adjoin ⟨H,p,q,a,rfl⟩
    exact ⟨_,⟨_,hm,rfl⟩,he⟩
  let Z (g : C(Spin N, ℝ)) :=
    ∀ (H : C(Disc i j, ℝ)) p q a, L (g * oneSiteTest H p q a) = 0
  have hz (f) (hf : f ∈ A) : L f = 0 := by
    have hm : ∀ g, Z g → Z (f * g) := by
      refine Algebra.adjoin_induction (p := fun u _ => ∀ g, Z g → Z (u * g)) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨K,r,t,b,rfl⟩ g hg H p q a
        rw [mul_comm (oneSiteTest K r t b) g, mul_assoc, oneSiteTest_mul, mul_smul_comm,
          mul_add, map_smul, map_add, hg, hg, add_zero, smul_zero]
      · intro c g hg H p q a
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, map_smul,
          hg, smul_zero]
      · intro u v _ _ hu hv g hg H p q a
        rw [add_mul, add_mul, map_add, hu g hg, hv g hg, zero_add]
      · intro u v _ _ hu hv g hg
        rw [mul_assoc]
        exact hu _ (hv g hg)
    have h1 : Z 1 := fun H p q a => by rw [one_mul, oneSiteTest_reduce hij h]
    simpa only [oneSiteTest_one, mul_one] using hm 1 h1 1 0 0 1
  have hc : closure (A : Set C(Spin N, ℝ)) ⊆ {f | L f = 0} :=
    closure_minimal (fun _ hf => hz _ hf) (isClosed_eq L.continuous continuous_const)
  exact ContinuousLinearMap.ext fun f =>
    hc (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A ha f)

theorem integral_oneSite_mirror {μ : ProbabilityMeasure (SpinConfiguration N)} (hij : i ≠ j)
    (h : ∀ (l : ℕ) (H : C(Record i j, ℝ)),
      (∫ σ, H (pr i j σ) * (sample i j σ ^ l).im ∂μ.toMeasure) = 0)
    (F : C(Spin N, ℝ)) :
    (∫ σ, F (σ 0) ∂μ.toMeasure) =
      ∫ σ, F (rotateSpin (Sign.mirror (axis j)) (σ 0)) ∂μ.toMeasure := by
  let r : C(SpinConfiguration N, Spin N) := ⟨fun σ => σ 0, continuous_apply _⟩
  let v : C(SpinConfiguration N, Spin N) :=
    ⟨_, (rotateSpin (Sign.mirror (axis j))).continuous.comp r.continuous⟩
  let L := (testIntegral μ.toMeasure).comp (ContinuousMap.compCLM ℝ ℝ r) -
    (testIntegral μ.toMeasure).comp (ContinuousMap.compCLM ℝ ℝ v)
  have hL : L = 0 := by
    apply oneSiteTest_ext hij
    intro H l a
    let G := oneSiteTest H l 0 a
    let K : C(Record i j, ℝ) := H.comp ⟨_, continuous_apply 0⟩
    change (∫ σ, G.comp r σ ∂μ.toMeasure) - (∫ σ, G.comp v σ ∂μ.toMeasure) = 0
    rw [← integral_sub ((G.comp r).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((G.comp v).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    calc
      _ = ∫ σ, (-2 * a.im) * (K (pr i j σ) * (sample i j σ ^ l).im) ∂μ.toMeasure := by
        refine integral_congr_ae (ae_of_all _ fun σ => ?_)
        change oneSiteTest H l 0 a (σ 0) -
            oneSiteTest H l 0 a (rotateSpin (Sign.mirror (axis j)) (σ 0)) =
          (-2 * a.im) * (H (spinProj i j (σ 0)) * (coord i j (σ 0) ^ l).im)
        simp only [oneSiteTest, ContinuousMap.coe_mk, pow_zero, mul_one, spinProj_mirror_axis,
          coord_mirror_axis hij, ← map_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      _ = 0 := by rw [integral_const_mul, h, mul_zero]
  exact sub_eq_zero.mp (show L F = 0 by rw [hL]; rfl)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
