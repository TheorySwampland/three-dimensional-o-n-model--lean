module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Norm

/-! Reflection through the coordinate plane acts exactly on the lattice sums.
On a diagonal label it reflects its cell and conjugates the character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {D R n g : ℕ}

/-- Site reflection in the coordinate plane. -/
def flip : Site → Site := (Normal.axis 0).mirror 0

theorem flip_apply (x : Site) (k : Fin 3) : flip x k = if k = 0 then -x k else x k := by
  change x k + (0 - 2 * x 0) * (Pi.single 0 1 : Site) k = _
  by_cases h : k = 0
  · rw [h, Pi.single_eq_same, ite_eq_left rfl]
    ring
  · rw [Pi.single_eq_of_ne h, mul_zero, add_zero, ite_eq_right h]

theorem flip_flip (x : Site) : flip (flip x) = x := by
  funext k
  rw [flip_apply, flip_apply]
  split_ifs <;> simp

theorem flip_box {x : Site} (hx : x ∈ box n) : flip x ∈ box n := by
  rw [Pressure.box_mem_iff] at hx ⊢
  intro k
  rw [flip_apply]
  have := hx k
  split_ifs <;> omega

theorem flip_point (R : ℕ) (x : Site) : Tensor.point R (flip x) = turn (Tensor.point R x) := by
  ext k
  simp only [Tensor.point_apply, flip_apply, turn, PiLp.toLp_apply]
  split_ifs <;> simp [neg_div]

theorem turn_bump (g : ℕ) (x : Cell) (p : Space) :
    bump g x (turn p) = bump g (mirror x) p := by
  have hs (t : ℝ) : trapezoid g (1 - t) = trapezoid g t := by
    rw [trapezoid, trapezoid, sub_sub_cancel, min_comm (2 ^ (g + 3) * (1 - t) - 1)]
  refine prod_congr rfl fun k _ => ?_
  simp only [mirror_apply, turn, PiLp.toLp_apply]
  split_ifs
  · rw [← hs]
    push_cast
    congr 1
    ring
  · rfl

theorem flip_value {d e : Chain.Paint N} (hw : ∀ p, d.window (turn p) = e.window p)
    (hs : ∀ v, conj (d.spin v) = e.spin v)
    (hu : d.unit i j ν R = e.unit i j ν R) (s : SpinConfiguration N) (L : ℕ) :
    conj (d.value i j ν L R (s ∘ flip)) = e.value i j ν L R s := by
  rw [Chain.Paint.value, Chain.Paint.value, Chain.sample_sum _ (fun _ => by simp),
    Chain.sample_sum _ (fun _ => by simp), map_div₀, Complex.conj_ofReal, hu, map_sum]
  refine congrArg (· / _) (sum_nbij' flip flip (fun _ h => flip_box h) (fun _ h => flip_box h)
    (fun x _ => flip_flip x) (fun x _ => flip_flip x) fun x _ => ?_)
  rw [map_mul, Complex.conj_ofReal, hs, Function.comp_apply, flip_point, ← hw, Capacity.turn_turn]

variable (E : Frame N)

theorem flip_tensor (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R g : ℕ) (x : Cell) (p : ZMod 3) (s : SpinConfiguration N) :
    conj ((tensor E p (bump g x)).value i j ν L R (s ∘ flip)) =
      (tensor E (-p) (bump g (mirror x))).value i j ν L R s := by
  refine flip_value (d := tensor E p (bump g x)) (e := tensor E (-p) (bump g (mirror x)))
    (turn_bump g x) (fun v => ?_) rfl s L
  rw [spin, spin, point, point, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, color_neg]

theorem flip_ordinary (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R : ℕ) (a : ZMod 3) {f k : Space → ℝ} (h : ∀ p, f (turn p) = k p)
    (s : SpinConfiguration N) :
    conj ((ordinary E a f).value i j ν L R (s ∘ flip)) =
      (ordinary E a k).value i j ν L R s := by
  refine flip_value (d := ordinary E a f) (e := ordinary E a k) h (fun v => ?_) rfl s L
  rw [ordinary_spin, ordinary_spin, Complex.conj_ofReal]

theorem conj_ordinary (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R : ℕ) (a : ZMod 3) (f : Space → ℝ) (s : SpinConfiguration N) :
    conj ((ordinary E a f).value i j ν L R s) = (ordinary E a f).value i j ν L R s := by
  simp only [Chain.Paint.value, Finsupp.sum, map_div₀, Complex.conj_ofReal, map_sum, map_mul,
    ordinary_spin]

theorem conj_magnetic (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (D R : ℕ) (p : ZMod 3) (t : ℝ) (f f' : Fin n → Space → ℝ) (s : SpinConfiguration N) :
    conj (magnetic E i j ν D R p t f f' s) = magnetic E i j ν D R (-p) t f f' s := by
  simp only [magnetic, map_sum, map_mul, Complex.conj_ofReal, duo, conj_ordinary, chi_neg]

theorem flip_magnetic (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (D R : ℕ) (p : ZMod 3) (t : ℝ) {f f' k k' : Fin n → Space → ℝ}
    (h : ∀ a x, f a (turn x) = k a x) (h' : ∀ a x, f' a (turn x) = k' a x)
    (s : SpinConfiguration N) :
    conj (magnetic E i j ν D R p t f f' (s ∘ flip)) = magnetic E i j ν D R (-p) t k k' s := by
  simp only [magnetic, map_sum, map_mul, Complex.conj_ofReal, duo, chi_neg]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [flip_ordinary E i j ν _ R b (h a), flip_ordinary E i j ν _ R b (h' a)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
