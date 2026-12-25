module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Local
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Pair

/-! The residue of a double label minus the ordinary label as an observable. Its reflected
square in a coordinate plane is the form `gap` at the point and its mirror image, up to a
vanishing error, tensor/close.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε : ℝ} {p q : Space} {L R : ℕ}

/-- The word of the residue. -/
def residueWord (L : ℕ) (ε : ℝ) (p : Space) (R : ℕ) : List Atom :=
  [.wave false (shell L ε p R),.pole true (corner R p)]

/-- The residue minus the ordinary label. -/
def gapWord (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ) (p : Space)
    (R : ℕ) : List (ℝ × List Atom) :=
  [(1,residueWord L ε p R),(-(2 * coefficient i j ν R),[.site true (corner R p)])]

/-- The height of the plane between two points on the axis `a`. -/
def between (a : Fin 3) (p q : Space) (R : ℕ) : ℤ := corner R p a + corner R q a

/-- The mirror as a permutation of the sites. -/
def mirrorPerm (a : Fin 3) (k : ℤ) : Equiv.Perm Site :=
  ((Normal.axis a).mirror_involutive k).toPerm

theorem mirrorPerm_apply (a : Fin 3) (k : ℤ) (x : Site) (l : Fin 3) :
    mirrorPerm a k x l = if l = a then k - x a else x l := by
  change (Normal.axis a).mirror k x l = _
  rw [Normal.axis_mirror]
  by_cases h : l = a
  · subst h
    simp [axisReflection]
  · simp [axisReflection,h]

/-- The mirror image of a point on the axis `a`. -/
def IsImage (a : Fin 3) (p q : Space) : Prop := ∀ l, l ≠ a → p l = q l

theorem mirror_corner {a : Fin 3} (h : IsImage a p q) (R : ℕ) :
    mirrorPerm a (between a p q R) (corner R p) = corner R q := by
  funext l
  rw [mirrorPerm_apply]
  split_ifs with hl
  · subst hl
    simp [between]
  · simp only [corner,h l hl]

theorem mirror_carries {a : Fin 3} (h : IsImage a p q) (hR : 1 ≤ R) :
    Carries R (mirrorPerm a (between a p q R)) p q := by
  intro x
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  let v := point R x - p
  let v' : Space := WithLp.toLp 2 fun l => if l = a then -v a else v l
  have h1 : ‖v'‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [v']
    split_ifs with hl
    · rw [hl,norm_neg]
    · rfl
  let z := point R (mirrorPerm a (between a p q R) x) - q - v'
  have h2 (l : Fin 3) (hl : l ≠ a) : z l = 0 := by
    simp only [z,v',v,PiLp.sub_apply,Tensor.point_apply,mirrorPerm_apply,ite_eq_right hl,h l hl]
    ring
  have h2' : z a = (point R (corner R p) - p) a + (point R (corner R q) - q) a := by
    simp only [z,v',v,PiLp.sub_apply,Tensor.point_apply,mirrorPerm_apply,ite_true,between]
    push_cast
    ring
  have hz : ‖z‖ = |z a| := by
    rw [EuclideanSpace.norm_eq,Finset.sum_eq_single a (fun l _ hl => by rw [h2 l hl]; simp)
      (by simp),Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]
  have h3 : ‖z‖ ≤ 4 / R := by
    rw [hz,h2']
    refine (abs_add_le _ _).trans ?_
    have h4 := (Tensor.abs_apply_le _ a).trans (norm_corner_le hR p)
    have h5 := (Tensor.abs_apply_le _ a).trans (norm_corner_le hR q)
    calc _ ≤ 2 / (R:ℝ) + 2 / R := add_le_add h4 h5
      _ = 4 / R := by ring
  rw [show ‖point R x - p‖ = ‖v'‖ from h1.symm]
  exact (abs_norm_sub_norm_le _ _).trans h3

/-- The four words of the reflected square. -/
theorem echo_gap_eq {a : Fin 3} (h : IsImage a p q) (R : ℕ) :
    echo ν (.axis a) (between a p q R) (combination i j ν R (gapWord i j ν L ε p R)) =
      let θ := mirrorPerm a (between a p q R)
      let c := 2 * coefficient i j ν R
      mean i j ν R [.wave false (shell L ε p R),.pole true (corner R p),
          .wave true ((shell L ε p R).mapDomain θ),.pole false (corner R q)] -
        c * mean i j ν R [.wave false (shell L ε p R),.pole true (corner R p),
          .site false (corner R q)] -
        c * mean i j ν R [.site true (corner R p),.wave true ((shell L ε p R).mapDomain θ),
          .pole false (corner R q)] +
        c ^ 2 * mean i j ν R [.site true (corner R p),.site false (corner R q)] := by
  have h1 : (Normal.axis a).mirror (between a p q R) (corner R p) = corner R q := mirror_corner h R
  rw [echo_combination]
  simp only [gapWord,residueWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,mirrored,
    Atom.push,Atom.flip,Atom.site,Finsupp.mapDomain_single,h1,List.cons_append,List.nil_append,
    Bool.not_true,Bool.not_false,mirrorPerm,Function.Involutive.coe_toPerm]
  ring

/-- The reflected square of the residue minus the ordinary label. -/
theorem echo_gap (hb : Bounded i j ν) (hp' : Positive i j ν) (hε : 0 < ε) (hL : 1 ≤ L)
    {a : Fin 3} (h : IsImage a p q) (hpq : 6 * ε ≤ ‖p - q‖) (hp : ‖p‖ + 2 * ε < L)
    (hq : ‖q‖ + 2 * ε < L) :
    Tendsto (fun R => echo ν (.axis a) (between a p q R) (combination i j ν R (gapWord i j ν L ε p R)) -
      gap i j ν L ε p q R) atTop (𝓝 0) := by
  obtain ⟨b,hbd⟩ := hp'.norm_le
  have hw (U : ℕ → List Atom) (hU : (∀ R, U R = [.wave false (shell L ε p R),
      .pole true (corner R p)]) ∨ ∀ R, U R = [.site true (corner R p)]) :
      Tendsto (fun R => mean i j ν R (U R ++ [.wave true ((shell L ε p R).mapDomain
        (mirrorPerm a (between a p q R))),.pole false (corner R q)]) -
          mean i j ν R (U R ++ [.wave true (shell L ε q R),.pole false (corner R q)]))
            atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [carried_word hb hε hL (max ‖p‖ ‖q‖) (half_pos hη),eventually_ge_atTop 1]
      with R h1 hR
    rw [Real.dist_eq,sub_zero]
    rcases hU with hU | hU
    · rw [hU R]
      exact (h1 p q p _ true _ [_] _ (.wave false (shell L ε p R)) (.pole true (corner R p)) hp hq
        (le_max_right _ _) (le_max_left _ _) hpq (mirror_carries h hR) ⟨false,.inl rfl⟩
        ⟨true,.inl rfl⟩ ⟨false,rfl⟩ (List.Sublist.refl _) (List.Sublist.refl _)).trans_lt
          (half_lt_self hη)
    · rw [hU R]
      exact (h1 p q p _ true _ [_] _ (.wave false (shell L ε p R)) (.site true (corner R p)) hp hq
        (le_max_right _ _) (le_max_left _ _) hpq (mirror_carries h hR) ⟨false,.inl rfl⟩
        ⟨true,.inr rfl⟩ ⟨false,rfl⟩ (List.sublist_cons_self _ _) (List.Sublist.refl _)).trans_lt
          (half_lt_self hη)
  have h1 := hw _ (.inl fun _ => rfl)
  have h2 := (tendsto_mul_zero hbd (hw _ (.inr fun _ => rfl))).const_mul (-2)
  have h3 := h1.add h2
  simp only [mul_zero,add_zero] at h3
  refine h3.congr fun R => ?_
  have h4 : read i j ν (.spot false q :: taken true L ε p) R =
      mean i j ν R [.wave false (shell L ε p R),.pole true (corner R p),.site false (corner R q)] :=
    read_perm (W := taken true L ε p ++ [.spot false q])
      (List.perm_append_comm (l₁ := [Piece.spot false q]))
  rw [echo_gap_eq h,gap,h4]
  simp only [read,taken,Piece.well,Piece.atom,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,Bool.not_true,Bool.not_false,shell,Atom.site]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
