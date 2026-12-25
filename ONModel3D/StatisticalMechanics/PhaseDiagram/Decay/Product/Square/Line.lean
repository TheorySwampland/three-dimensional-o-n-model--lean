module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Ball

/-! At most one transverse coordinate, the scalar block of
non-gaussianity/reconnect/product.md, section on finite graphs. The two
copies share one sign, and the sum and the difference of the two signed
coordinates have the same sign at every site after the exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

/-- The action of one sign on the transverse ball. -/
def reverse (e : ℤˣ) : Disc i j → Disc i j :=
  move (if e = 1 then .refl ℝ _ else .neg ℝ)

theorem reverse_val (e : ℤˣ) (u : Disc i j) : (reverse e u).val = unit e • u.val := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [reverse,move,unit]

theorem reverse_mul (e f : ℤˣ) (u : Disc i j) : reverse (e*f) u = reverse e (reverse f u) := by
  apply Subtype.ext
  rw [reverse_val,reverse_val,reverse_val,unit_mul,mul_smul]

/-- One common sign for both transverse points. -/
def mirror (a b : ℤˣ) (p : Disc i j × Disc i j) : Disc i j × Disc i j :=
  Prod.map (reverse (a*b)) (reverse (a*b)) p

theorem continuous_mirror : Continuous fun q : (ℤˣ × ℤˣ) × (Disc i j × Disc i j) =>
    mirror q.1.1 q.1.2 q.2 :=
  continuous_prod_of_discrete_left.mpr fun a => by
    change Continuous (Prod.map (reverse (a.1*a.2)) (reverse (a.1*a.2)))
    exact (continuous_move _).prodMap (continuous_move _)

theorem mirror_preserving : MeasurePreserving
    (fun q : (ℤˣ × ℤˣ) × (Disc i j × Disc i j) => mirror q.1.1 q.1.2 q.2)
    ((fair.prod fair).prod ((discLaw i j).prod (discLaw i j)))
    ((discLaw i j).prod (discLaw i j)) := by
  let g (a : ℤˣ × ℤˣ) (p : Disc i j × Disc i j) := mirror a.1 a.2 p
  have hg : Measurable (Function.uncurry g) := continuous_mirror.measurable
  exact joint_preserving hg fun a => (move_preserving _).prod (move_preserving _)

/-- The signed transverse coordinate, zero for an empty index set. -/
def height (u : Disc i j) : ℝ := ∑ k, u.val k

theorem height_reverse (e : ℤˣ) (u : Disc i j) : height (reverse e u) = unit e * height u := by
  simp only [height,reverse_val,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem inner_height [Subsingleton (Residual i j)] (u w : Disc i j) :
    ⟪u.val,w.val⟫_ℝ = height u * height w := by
  rw [height,height,PiLp.inner_apply]
  rcases isEmpty_or_nonempty (Residual i j) with h | ⟨⟨k⟩⟩
  · simp
  · have := uniqueOfSubsingleton k
    simp [mul_comm]

theorem norm_height [Subsingleton (Residual i j)] (u : Disc i j) : ‖u.val‖ = |height u| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),sq_abs,← real_inner_self_eq_norm_sq,inner_height,sq]

/-- The sum is nonnegative and the second copy is the higher one. -/
def upper (i j : Fin N) : Set (Disc i j × Disc i j) :=
  {p | 0 ≤ height p.1 + height p.2 ∧ height p.1 ≤ height p.2}

theorem exists_upper (p : Disc i j × Disc i j) : ∃ e t : ℤˣ,
    Prod.map (reverse t) (reverse t) (flip e p) ∈ upper i j := by
  have hm (e t : ℤˣ) : Prod.map (reverse t) (reverse t) (flip e p) ∈ upper i j ↔
      0 ≤ unit t * height (flip e p).1 + unit t * height (flip e p).2 ∧
        unit t * height (flip e p).1 ≤ unit t * height (flip e p).2 := by
    simp only [upper,Set.mem_ofPred_eq,Prod.map_fst,Prod.map_snd,height_reverse]
  rcases le_total 0 (height p.1 + height p.2) with hs | hs <;>
    rcases le_total (height p.1) (height p.2) with hd | hd
  · exact ⟨1,1,(hm _ _).mpr (by simp [flip,unit,hs,hd])⟩
  · exact ⟨-1,1,(hm _ _).mpr (by simp [flip,unit,add_comm,hs,hd])⟩
  · exact ⟨-1,-1,(hm _ _).mpr (by simp [flip,unit]; constructor <;> linarith)⟩
  · exact ⟨1,-1,(hm _ _).mpr (by simp [flip,unit]; constructor <;> linarith)⟩

theorem line_split [Subsingleton (Residual i j)] {p q : Disc i j × Disc i j} (hp : p ∈ upper i j)
    (hq : q ∈ upper i j) : Split fun x y : (ℤˣ × ℤˣ) × (ℤˣ × ℤˣ) =>
    ⟪(mirror x.1.2 y.1.2 (flip (x.1.1*y.1.1) p)).1.val,
      (mirror x.2.2 y.2.2 (flip (x.2.1*y.2.1) q)).1.val⟫_ℝ +
    ⟪(mirror x.1.2 y.1.2 (flip (x.1.1*y.1.1) p)).2.val,
      (mirror x.2.2 y.2.2 (flip (x.2.1*y.2.1) q)).2.val⟫_ℝ := by
  have hu {r : (ℤˣ × ℤˣ) × (ℤˣ × ℤˣ) → ℤˣ} (hr : Continuous r) : Continuous fun x => unit (r x) :=
    continuous_unit.comp hr
  have h1 := (hu (r := fun x => x.1.2) (by fun_prop)).mul (hu (r := fun x => x.2.2) (by fun_prop))
  have h2 := h1.mul ((hu (r := fun x => x.1.1) (by fun_prop)).mul
    (hu (r := fun x => x.2.1) (by fun_prop)))
  have c1 : 0 ≤ (height p.1 + height p.2) * (height q.1 + height q.2) / 2 :=
    div_nonneg (mul_nonneg hp.1 hq.1) zero_le_two
  have c2 : 0 ≤ (height p.1 - height p.2) * (height q.1 - height q.2) / 2 :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp.2) (sub_nonpos.mpr hq.2))
      zero_le_two
  convert ((Split.single h1).smul c1).add ((Split.single h2).smul c2) using 3
  simp only [mirror,Prod.map_fst,Prod.map_snd,inner_height,height_reverse,unit_mul,
    flip_first _ _ height,flip_second _ _ height,Pi.mul_apply]
  ring

theorem line_block [Subsingleton (Residual i j)] : IsBlock fair mirror (upper i j) where
  continuous := continuous_mirror
  preserving := mirror_preserving
  first _ _ _ := LinearIsometryEquiv.norm_map _ _
  second _ _ _ := LinearIsometryEquiv.norm_map _ _
  order p hp := by
    rw [norm_height,norm_height]
    exact (abs_le.mpr ⟨by linarith [hp.1],hp.2⟩).trans (le_abs_self _)
  normal p := by
    obtain ⟨e,t,h⟩ := exists_upper p
    refine ⟨e,t,_,h,fun f a b => ?_⟩
    have hc (g : ℤˣ) (r : Disc i j × Disc i j) : flip g (Prod.map (reverse t) (reverse t) r) =
        Prod.map (reverse t) (reverse t) (flip g r) := by
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp [flip,Prod.map,Prod.swap]
    have hs : t*a*b*t = a*b := by
      rw [mul_comm,← mul_assoc,← mul_assoc,Int.units_mul_self,one_mul]
    rw [hc,flip_flip,mul_right_comm,Int.units_mul_self,one_mul]
    simp only [mirror,Prod.map,← reverse_mul,hs]
  split _ hp _ hq := line_split hp hq

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
