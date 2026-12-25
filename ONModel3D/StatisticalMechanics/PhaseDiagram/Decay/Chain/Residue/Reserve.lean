module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Mirror

/-! The two-point function of the double labels is at least that of `α` times the square of the
ordinary label, as a quadratic form in the points on one side of a plane, decay-vanish.md,
四.11. For one point this is the lower bound at a mirror image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_nonneg)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {a : Fin 3} {m δ : ℝ}

/-- Double labels at the sites `x`, minus `α` times two ordinary labels at `y` and `z`. -/
def excess (α : ℝ) (c : Fin n → ℝ) (x y z : Fin n → Site) : List (ℝ × List Atom) :=
  (List.finRange n).flatMap fun k => [(c k,[.pole true (x k)]),
    (-(c k * α),[.site true (y k),.site true (z k)])]

theorem excess_sum (α : ℝ) (c : Fin n → ℝ) (x y z : Fin n → Site) (f : ℝ × List Atom → ℝ) :
    ((excess α c x y z).map f).sum = ∑ k, (f (c k,[.pole true (x k)]) +
      f (-(c k * α),[.site true (y k),.site true (z k)])) := by
  have h (l : List (Fin n)) : ((l.flatMap fun k => [(c k,[Atom.pole true (x k)]),
      (-(c k * α),[Atom.site true (y k),.site true (z k)])]).map f).sum =
        (l.map fun k => f (c k,[.pole true (x k)]) +
          f (-(c k * α),[.site true (y k),.site true (z k)])).sum := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
      simp
  rw [excess,h,Fin.sum_univ_def]

/-- The reflected square. -/
theorem excess_echo (α : ℝ) (c : Fin n → ℝ) (x y z : Fin n → Site) (e : Normal) (h : ℤ) (R : ℕ) :
    echo ν e h (combination i j ν R (excess α c x y z)) = ∑ k, ∑ l, c k * c l *
      (mean i j ν R [.pole true (x k),.pole false (e.mirror h (x l))] -
        α * mean i j ν R [.pole true (x k),.site false (e.mirror h (y l)),.site false (e.mirror h (z l))] -
        α * mean i j ν R [.site true (y k),.site true (z k),.pole false (e.mirror h (x l))] +
        α ^ 2 * mean i j ν R [.site true (y k),.site true (z k),.site false (e.mirror h (y l)),
          .site false (e.mirror h (z l))]) := by
  rw [echo_combination,excess_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [excess_sum,excess_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mirrored,List.map_cons,List.map_nil,Atom.push,Atom.flip,Atom.site,Finsupp.mapDomain_single,
    List.cons_append,List.nil_append,Bool.not_true]
  ring

/-- The value of the quadratic form with legs at distance `δ` and `2 δ`. -/
def allot (a : Fin 3) (m δ : ℝ) (p q : Space) : ℝ :=
  let u := slide p a (-δ)
  let v := slide p a (-(2 * δ))
  let x := image a m (slide q a (-δ))
  let y := image a m (slide q a (-(2 * δ)))
  let q' := image a m q
  ‖x - p‖⁻¹ * ‖y - p‖⁻¹ + ‖u - q'‖⁻¹ * ‖v - q'‖⁻¹ -
    (‖u - x‖⁻¹ * ‖v - y‖⁻¹ + ‖u - y‖⁻¹ * ‖v - x‖⁻¹) / 2

theorem allot_limit {p q : Space} (hp : p a < m) (hq : q a < m) :
    Tendsto (fun δ => allot a m δ p q) (𝓝 0) (𝓝 (‖p - image a m q‖⁻¹ ^ 2)) := by
  have hs (p : Space) (f : ℝ → ℝ) (hf : Continuous f) : Continuous fun δ => slide p a (f δ) := by
    have he (t : ℝ) : slide p a t = p + t • (EuclideanSpace.single a 1 : Space) := by
      ext l
      by_cases hl : l = a
      · subst hl
        simp [slide]
      · simp [slide,hl]
    simp only [he]
    exact continuous_const.add (hf.smul continuous_const)
  have hs0 (p : Space) : slide p a 0 = p := by
    ext l
    simp [slide]
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Continuous fun δ => image a m (slide q a (f δ)) := by
    have h1 : (fun δ => image a m (slide q a (f δ))) = fun δ => slide q a (2 * (m - q a) - f δ) := by
      funext δ
      ext l
      simp only [image,slide_self]
      by_cases hl : l = a
      · subst hl
        simp only [slide,ite_true]
        ring
      · simp only [slide,ite_eq_right hl]
    rw [h1]
    exact hs q _ (by fun_prop)
  have hne : p ≠ image a m q := fun h => by
    have h1 := congrArg (fun x : Space => x a) h
    simp only [image_self] at h1
    linarith
  have c1 := hs p (fun δ => -δ) (by fun_prop)
  have c2 := hs p (fun δ => -(2 * δ)) (by fun_prop)
  have c3 := hi (fun δ => -δ) (by fun_prop)
  have c4 := hi (fun δ => -(2 * δ)) (by fun_prop)
  have hg {f g : ℝ → Space} (hf : Continuous f) (hg : Continuous g) (h0 : f 0 ≠ g 0) :
      Tendsto (fun δ => ‖f δ - g δ‖⁻¹) (𝓝 0) (𝓝 ‖f 0 - g 0‖⁻¹) :=
    ((hf.sub hg).norm.tendsto 0).inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h0))
  have z1 : slide p a (-0) = p := by rw [neg_zero,hs0]
  have z2 : slide p a (-(2 * 0)) = p := by rw [mul_zero,neg_zero,hs0]
  have z3 : slide q a (-0) = q := by rw [neg_zero,hs0]
  have z4 : slide q a (-(2 * 0)) = q := by rw [mul_zero,neg_zero,hs0]
  have t1 := (hg c3 continuous_const (by simpa only [z3] using hne.symm)).mul
    (hg c4 continuous_const (by simpa only [z4] using hne.symm))
  have t2 := (hg c1 continuous_const (by simpa only [z1] using hne)).mul
    (hg c2 continuous_const (by simpa only [z2] using hne))
  have t3 := (hg c1 c3 (by simpa only [z1,z3] using hne)).mul (hg c2 c4 (by simpa only [z2,z4] using hne))
  have t4 := (hg c1 c4 (by simpa only [z1,z4] using hne)).mul (hg c2 c3 (by simpa only [z2,z3] using hne))
  have t5 := (t1.add t2).sub ((t3.add t4).div_const 2)
  refine t5.congr' (.of_forall fun δ => rfl) |>.trans (le_of_eq ?_)
  simp only [z1,z2,z3,z4,norm_sub_rev (image a m q) p]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
