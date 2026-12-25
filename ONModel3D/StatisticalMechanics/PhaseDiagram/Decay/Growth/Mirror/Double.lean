module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Mirror.Chain
public import MaximalCorrelation.Basis

/-! Two double labels with their auxiliary labels, large-charge/tensorhardy.md (9).
Two parallel planes separate the two groups from each other. The reflected norm
of one group is bounded by the exchange of labels with a common pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- A bounded ratio on the left gives a bounded ratio on the right. -/
theorem axial_double_scale (h : BoundaryState β ν) (hij : i ≠ j) {r : ℕ} {c : ℝ}
    (hr : axial i j ν (r / 16) ≤ c * axial i j ν r) :
    axial i j ν r ≤ c ^ 4 * axial i j ν (4 * r) := by
  have hA := axial_pos h hij r
  have hs := axial_extend h hij (Nat.div_le_self r 16) 4
  have h4 : axial i j ν (r + 4 * (r - r / 16)) ≤ axial i j ν (4 * r) :=
    axial_anti h hij (by omega)
  have hp := pow_le_pow_left₀ (axial_pos h hij (r / 16)).le hr 4
  refine le_of_mul_le_mul_left ?_ (pow_pos hA 4)
  calc axial i j ν r ^ 4 * axial i j ν r = axial i j ν r ^ (4 + 1) := (pow_succ _ _).symm
    _ ≤ _ := hs
    _ ≤ (c * axial i j ν r) ^ 4 * axial i j ν (4 * r) :=
      mul_le_mul hp h4 (axial_pos h hij _).le (by positivity)
    _ = _ := by ring

/-- The reflected norm of a double label with its auxiliary label. -/
private theorem dipole_le (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν)
    {C c : ℝ} (hC : 0 < C) {r : ℕ} (hr : axial i j ν (r / 16) ≤ c * axial i j ν r)
    (ht : ∀ x u v : Site, r ≤ radius (u - x) → r ≤ radius (v - x) →
      triple i j ν x u v ≤ C * double i j ν (r / 64) *
        √(axial i j ν (radius (u - x)) * axial i j ν (radius (v - x))))
    {x v y w : Site} (hd : ∀ k, charge i j k ν (y - x) = charge i j k ν (axis (4 * r)))
    (hyx : r ≤ radius (y - x)) (hvx : r ≤ radius (v - x)) (hwy : r ≤ radius (w - y))
    (hwv : r ≤ radius (w - v)) :
    table i j ν {x, x, w} {v, y, y} ≤
      c ^ 4 * (2 + C) ^ 2 * (double i j ν (r / 64) ^ 2 * axial i j ν r) := by
  have p := profile h hij
  let A := axial i j ν r
  let B := double i j ν (r / 64)
  have hA : 0 < A := p.pos r
  have hB : 0 < B := p.double_pos _
  have hg {z : Site} (hz : r ≤ radius z) : charge i j 1 ν z ≤ A := (p.axis_le z).trans (p.anti hz)
  have hrt {z z' : Site} (hz : r ≤ radius z) (hz' : r ≤ radius z') :
      √(axial i j ν (radius z) * axial i j ν (radius z')) ≤ A := by
    refine Real.sqrt_le_iff.mpr ⟨hA.le, ?_⟩
    rw [sq]
    exact mul_le_mul (p.anti hz) (p.anti hz') (p.pos _).le hA.le
  have hex := e.cross {x} {y} x w y v
  have h₁ : (x ::ₘ w ::ₘ {x} : Multiset Site) = {x, x, w} :=
    congrArg (x ::ₘ ·) (Multiset.pair_comm w x)
  have h₂ : (y ::ₘ v ::ₘ {y} : Multiset Site) = {v, y, y} := Multiset.cons_swap y v {y}
  rw [h₁, h₂] at hex
  have hxy : A ≤ c ^ 4 * table i j ν {x} {y} := by
    rw [p.one, hd]
    exact axial_double_scale h hij hr
  have hK : table i j ν {x, x} {y, y} ≤ B ^ 2 := by
    rw [p.two, hd, ← double_sq h hij]
    exact pow_le_pow_left₀ (p.double_pos _).le (p.double_anti (by omega)) 2
  have hQ : table i j ν {w, x} {v, y} ≤ 4 * A ^ 2 :=
    e.quad_bound p (hg (by rwa [radius_comm])) (hg hyx) (hg (by rwa [radius_comm])) (hg hvx)
  have hT₁ : table i j ν {x, x} {v, y} ≤ C * B * A :=
    (ht x v y hvx hyx).trans (mul_le_mul_of_nonneg_left (hrt hvx hyx) (by positivity))
  have hT₂ : table i j ν {w, x} {y, y} ≤ C * B * A := by
    have hxy' : r ≤ radius (x - y) := by rwa [radius_comm]
    rw [p.flip]
    exact (ht y w x hwy hxy').trans (mul_le_mul_of_nonneg_left (hrt hwy hxy') (by positivity))
  have hs₁ : √(table i j ν {x, x} {y, y} * table i j ν {w, x} {v, y}) ≤ 2 * (B * A) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact (mul_le_mul hK hQ (p.nonneg _ _) (by positivity)).trans_eq (by ring)
  have hs₂ : √(table i j ν {x, x} {v, y} * table i j ν {w, x} {y, y}) ≤ C * (B * A) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact (mul_le_mul hT₁ hT₂ (p.nonneg _ _) (by positivity)).trans_eq (by ring)
  have hn := p.nonneg {x, x, w} {v, y, y}
  have hf := (Real.sqrt_le_iff.mp (hex.trans (add_le_add hs₁ hs₂))).2
  refine le_of_mul_le_mul_left ?_ hA
  calc A * table i j ν {x, x, w} {v, y, y}
      ≤ c ^ 4 * table i j ν {x} {y} * table i j ν {x, x, w} {v, y, y} :=
        mul_le_mul_of_nonneg_right hxy hn
    _ = c ^ 4 * (table i j ν {x, x, w} {v, y, y} * table i j ν {x} {y}) := by ring
    _ ≤ c ^ 4 * (2 * (B * A) + C * (B * A)) ^ 2 := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

/-- The two groups are separated in the direction `a`. -/
private theorem double_oriented (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν)
    {C c : ℝ} (hC : 0 < C)
    (ht : ∀ r : ℕ, axial i j ν (r / 16) ≤ c * axial i j ν r →
      ∀ x u v : Site, r ≤ radius (u - x) → r ≤ radius (v - x) →
        triple i j ν x u v ≤ C * double i j ν (r / 64) *
          √(axial i j ν (radius (u - x)) * axial i j ν (radius (v - x))))
    {r s : ℕ} (hr : axial i j ν (r / 16) ≤ c * axial i j ν r)
    (hs : axial i j ν (s / 16) ≤ c * axial i j ν s) {x y : Site} (a : Fin 3)
    (hxr : 64 * (r : ℤ) ≤ x a - y a) (hxs : 64 * (s : ℤ) ≤ x a - y a) :
    table i j ν {x, x, y + axis s} {x + axis r, y, y} ≤
      c ^ 4 * (2 + C) ^ 2 * (double i j ν (r / 64) * double i j ν (s / 64) *
        √(axial i j ν r * axial i j ν s)) := by
  have p := profile h hij
  let n := Normal.axis a
  let J : ℤ := 2 * x a - 4 * r
  let K : ℤ := 2 * y a + 4 * s
  have ha (m : ℕ) : 0 ≤ axis m a ∧ axis m a ≤ m := by
    rw [axis, Pi.single_apply]
    split <;> omega
  have hm (z : Site) (L : ℤ) : n.mirror L z - z = Pi.single a (L - 2 * z a) :=
    axis_displacement z a L
  have hiso (z z' : Site) (L : ℤ) : radius (n.mirror L z - n.mirror L z') = radius (z - z') := by
    have hd := (n.mirror_isometry L).dist_eq z z'
    rw [← radius_sub, ← radius_sub] at hd
    exact_mod_cast hd
  have hrad (t : ℤ) : t.natAbs ≤ radius (Pi.single a t) := by
    simpa using coord_le (Pi.single a t) a
  have hx := dipole_le h hij e hC hr (ht r hr) (x := x) (v := x + axis r) (y := n.mirror J x)
    (w := n.mirror J (x + axis r))
    (fun k => by rw [hm, charge_single h]; congr 2; unfold J; omega)
    (by rw [hm]; refine le_trans ?_ (hrad _); unfold J; omega)
    (by rw [add_sub_cancel_left, radius_axis])
    (by rw [hiso, add_sub_cancel_left, radius_axis])
    (by
      rw [hm]
      refine le_trans ?_ (hrad _)
      rw [Pi.add_apply]
      have := ha r
      unfold J
      omega)
  have hy := dipole_le h hij e hC hs (ht s hs) (x := y) (v := y + axis s) (y := n.mirror K y)
    (w := n.mirror K (y + axis s))
    (fun k => by rw [hm, charge_single h]; congr 2; unfold K; omega)
    (by rw [hm]; refine le_trans ?_ (hrad _); unfold K; omega)
    (by rw [add_sub_cancel_left, radius_axis])
    (by rw [hiso, add_sub_cancel_left, radius_axis])
    (by
      rw [hm]
      refine le_trans ?_ (hrad _)
      rw [Pi.add_apply]
      have := ha s
      unfold K
      omega)
  have hq := table_mirror (P := {x, x}) (M := {x + axis r}) (P' := {y, y}) (M' := {y + axis s})
    h hij n (K := K) (J := J) (by unfold K J; omega) (by simp) (by simp)
    (fun z hz => by
      have := ha r
      simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons,
        Multiset.mem_singleton] at hz
      change J ≤ 2 * z a
      unfold J
      rcases hz with (rfl | rfl) | rfl
      · omega
      · omega
      · rw [Pi.add_apply]; omega)
    (fun z hz => by
      have := ha s
      simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons,
        Multiset.mem_singleton] at hz
      change 2 * z a ≤ K
      unfold K
      rcases hz with (rfl | rfl) | rfl
      · omega
      · omega
      · rw [Pi.add_apply]; omega)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.cons_add, Multiset.singleton_add] at hq
  simp only [← Multiset.insert_eq_cons] at hq
  have hA := p.pos r
  have hA' := p.pos s
  have hB := p.double_pos (r / 64)
  have hB' := p.double_pos (s / 64)
  refine le_of_sq_le_sq (hq.trans ((mul_le_mul hx hy (p.nonneg _ _) (by positivity)).trans_eq ?_))
    (by positivity)
  rw [mul_pow _ (_ * √_), mul_pow _ (√_), Real.sq_sqrt (by positivity)]
  ring

/-- Two double labels with their auxiliary labels, tensorhardy.md (9). -/
theorem mirror (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) (c : ℝ) :
    ∃ C : ℝ, ∀ r s : ℕ, 64 ≤ r → 64 ≤ s →
      axial i j ν (r / 16) ≤ c * axial i j ν r → axial i j ν (s / 16) ≤ c * axial i j ν s →
      ∀ x y : Site, 64 * r ≤ radius (x - y) → 64 * s ≤ radius (x - y) →
        table i j ν {x, x, y + axis s} {x + axis r, y, y} ≤
          C * (double i j ν (r / 64) * double i j ν (s / 64) *
            √(axial i j ν r * axial i j ν s)) := by
  obtain ⟨C, hC, ht⟩ := chain_bound h hij e c
  refine ⟨c ^ 4 * (2 + C) ^ 2, fun r s _ _ hr hs x y hxr hxs => ?_⟩
  obtain ⟨a, ha⟩ := exists_coord (x - y)
  rw [← ha, Pi.sub_apply] at hxr hxs
  rcases le_total (y a) (x a) with hxy | hxy
  · exact double_oriented h hij e hC ht hr hs a (by omega) (by omega)
  · have hd := double_oriented h hij e hC ht hs hr (x := y) (y := x) a (by omega) (by omega)
    have he (z w : Site) : ({z, z, w} : Multiset Site) = {w, z, z} :=
      (congrArg (z ::ₘ ·) (Multiset.pair_comm z w)).trans (Multiset.cons_swap z w {z})
    rw [table_flip, he x, ← he y, mul_comm (double i j ν (r / 64)), mul_comm (axial i j ν r)]
    exact hd

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
