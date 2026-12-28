module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Mesh

/-!
# The fixed-ratio shell limit of the six-pair stencil

The lattice reflection about height h becomes an exact planar
reflection about height h/R. Distinctness in the limit follows from
the two pairs lying strictly on opposite sides of that plane.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical QFTInfra.Foundation
open Critical.Interaction hiding radius
open Insertion.Radial (Index color dir)

open MeasureTheory Filter Construction Geometry
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

theorem plane_involutive (q : ℝ) : Function.Involutive (plane q) := by
  intro x
  funext d
  by_cases hd : d = 2
  · subst d
    simp [plane]
  · simp [plane, hd]

private theorem below_plane {q : ℝ} {x : Point 2} (h : radius x < q) :
    x 2 < q := by
  have hh : x 2 ^ 2 ≤ radius x ^ 2 := by
    rw [radius_sq, dotProduct, sq]
    exact Finset.single_le_sum (f := fun d => x d * x d)
      (fun d _ => mul_self_nonneg _) (Finset.mem_univ _)
  exact lt_of_le_of_lt (by nlinarith [show 0 ≤ radius x from Real.sqrt_nonneg _]) h

private theorem reflected_ne {q : ℝ} {x y : Point 2}
    (hx : radius x < q) (hy : radius y < q) : plane q x ≠ y := by
  intro he
  have hc := congrFun he 2
  rw [plane, Function.update_self] at hc
  linarith [below_plane hx, below_plane hy]

theorem plane_pair_injective {q u : ℝ} (hu : 0 < u) (hq : u < q) (i j : Index) :
    Function.Injective ![plane q (u • dir i), plane q (-(u • dir i)),
      u • dir j, -(u • dir j)] := by
  have h (k : Index) : u • dir k ≠ -(u • dir k) :=
    fun he => smul_ne_zero hu.ne' (Insertion.Radial.dir_ne k) (neg_eq_self.mp he.symm)
  have hp (k : Index) : radius (u • dir k) < q := by
    rwa [Insertion.Radial.radius_face hu]
  have hn (k : Index) : radius (-(u • dir k)) < q := by rw [radius_neg]; exact hp k
  have hab := (plane_involutive q).injective.ne (h i)
  have hac := reflected_ne (hp i) (hp j)
  have had := reflected_ne (hp i) (hn j)
  have hbc := reflected_ne (hn i) (hp j)
  have hbd := reflected_ne (hn i) (hn j)
  simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, Fin.forall_fin_succ]
  simp [hab, hac, had, hbc, hbd, h j, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, (h j).symm]

theorem position_endpoint (R : ℕ+) (i : Index) :
    position (inverseWidth R) (endpoint R i) = Real.sqrt 2 • dir i := by
  have hr : (R.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.pos.ne'
  rw [endpoint, position_offset, mul_assoc]
  simp only [inverseWidth, inv_mul_cancel₀ hr, mul_one, dir]

theorem position_axis_plane (R : ℕ+) (h : ℕ) (v : Site) :
    position (inverseWidth R) (axisReflection 2 (2 * h) v) =
      plane ((h : ℝ) / R.val) (position (inverseWidth R) v) := by
  funext i
  by_cases hi : i = 2
  · subst i
    simp [position, axisReflection, inverseWidth, plane, div_eq_mul_inv]
    ring
  · simp [position, axisReflection, plane, hi]

theorem position_packetSites (R : ℕ+) (h : ℕ) (i j : Index) :
    position (inverseWidth R) ∘ packetSites R (axisReflection 2 (2 * h)) i j =
      ![plane ((h : ℝ) / R.val) (Real.sqrt 2 • dir i),
        plane ((h : ℝ) / R.val) (-(Real.sqrt 2 • dir i)), Real.sqrt 2 • dir j,
          -(Real.sqrt 2 • dir j)] := by
  funext p
  fin_cases p <;>
    simp [packetSites, position_axis_plane, position_neg_site, position_endpoint]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K : Kernel 2}
    {Δ B : ℝ} {z : Spacing → Spacing} {q : ℝ} {R : ℕ → ℕ+} {h : ℕ → ℕ}

private theorem centers_tendsto
    (hl : Tendsto (fun k => (h k : ℝ) / (R k).val) atTop (𝓝 q)) (i j : Index) :
    Tendsto (fun k => position (inverseWidth (R k)) ∘
        packetSites (R k) (axisReflection 2 (2 * h k)) i j) atTop
      (𝓝 ![plane q (Real.sqrt 2 • dir i), plane q (-(Real.sqrt 2 • dir i)),
        Real.sqrt 2 • dir j, -(Real.sqrt 2 • dir j)]) := by
  simp only [position_packetSites]
  have hp (x : Point 2) : Continuous (fun q : ℝ => plane q x) :=
    continuous_const.update 2 (by fun_prop)
  refine tendsto_pi_nhds.mpr fun p => ?_
  fin_cases p <;> simp
  · exact ((hp _).tendsto _).comp hl
  · exact ((hp _).tendsto _).comp hl

/-- The reflected four-spin average is evaluated before taking a square
root, so no sign of a microscopic correlation has to be assumed. -/
theorem packet_tendsto (hk : HasSpinKernelLimit ν z K 4) (hR : Tendsto R atTop atTop)
    (hl : Tendsto (fun k => (h k : ℝ) / (R k).val) atTop (𝓝 q))
    (hq : Real.sqrt 2 < q) (A : Tensor) :
    Tendsto (fun k => ((R k).val : ℝ) ^ 6 * ∫ σ, template Δ B z (R k) A σ *
      template Δ B z (R k) A (σ ∘ axisReflection 2 (2 * h k)) ∂ν.toMeasure)
        atTop (𝓝 (planePair K Δ B A q (Real.sqrt 2))) := by
  have ha : Vanishing (fun k => inverseWidth (R k)) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_PNat_val_atTop_atTop.comp hR)).inv_tendsto_atTop
  simp only [packet_integral, planePair]
  refine tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => ?_
  exact (hk (packetLabels i j) _ (plane_pair_injective (by positivity) hq i j)
    _ ha _ (centers_tendsto hl i j)).const_mul _

/-- The third power of the actual mirror height supplies the shell scale. -/
theorem mirror_tendsto (hk : HasSpinKernelLimit ν z K 4) (hR : Tendsto R atTop atTop)
    (hl : Tendsto (fun k => (h k : ℝ) / (R k).val) atTop (𝓝 q))
    (hq : 32 ≤ q) (c : Part) :
    Tendsto (fun k => (h k : ℝ) ^ 3 * mirror ν (template Δ B z (R k) (polarization c)) (h k))
      atTop (𝓝 (q ^ 3 * Real.sqrt (planePair K Δ B (polarization c) q (Real.sqrt 2)))) := by
  have hq' : Real.sqrt 2 < q :=
    (show Real.sqrt 2 < 32 by norm_num [Real.sqrt_lt]).trans_le hq
  have hp := packet_tendsto (Δ := Δ) (B := B) hk hR hl hq' (polarization c)
  refine ((hl.pow 3).mul hp.sqrt).congr fun k => ?_
  have hr : 0 < ((R k).val : ℝ) := Nat.cast_pos.mpr (R k).pos
  rw [show ((R k).val : ℝ) ^ 6 = (((R k).val : ℝ) ^ 3) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), div_pow,
    ← mul_assoc, div_mul_cancel₀ _ (pow_pos hr _).ne']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
