module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Local

/-!
# First angular jet of an odd shell

For an antisymmetric pair the value at the pole and the two tangent
derivatives form a vector. On a pure vector mode these are its three
components. The translation Gram relation passes to this jet.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry Stress.Shear.Angle
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F J U D : Point 2 → E} {P K : Fin 3 → Point 2 → E}

/-- The value at the north pole and the two tangent derivatives there. -/
def jet (F : Point 2 → E) : Fin 3 → E :=
  ![F (e 0), first F (e 0) (e 1), first F (e 0) (e 2)]

theorem jet_zero (F : Point 2 → E) : jet F 0 = F (e 0) := rfl

theorem jet_one (F : Point 2 → E) : jet F 1 = first F (e 0) (e 1) := rfl

theorem jet_two (F : Point 2 → E) : jet F 2 = first F (e 0) (e 2) := rfl

theorem jet_congr (h : ∀ x : Point 2, radius x = 1 → F x = J x) (i : Fin 3) :
    jet F i = jet J i := by
  fin_cases i
  · exact h _ (radius_e 0)
  · exact test_congr h 1
  · exact test_congr h 2

theorem jet_inner_left (hf : Regular F) (a : E) (i : Fin 3) :
    jet (fun p => ⟪F p, a⟫) i = ⟪jet F i, a⟫ := by
  fin_cases i
  · rfl
  · exact test_inner_left hf a 1
  · exact test_inner_left hf a 2

theorem jet_inner_right (hf : Regular F) (a : E) (i : Fin 3) :
    jet (fun p => ⟪a, F p⟫) i = ⟪a, jet F i⟫ := by
  simpa only [real_inner_comm a] using jet_inner_left hf a i

theorem jet_rhs {a b c : Point 2 → ℝ} (i j k : Fin 3)
    (ha : Regular a) (hb : Regular b) (hc : Regular c) :
    jet (fun x => rhs i j (a x) (b x) (c x)) k =
      rhs i j (jet a k) (jet b k) (jet c k) := by
  fin_cases k
  · rfl
  · exact test_rhs i j 1 ha hb hc
  · exact test_rhs i j 2 ha hb hc

theorem jet_twist_self (F : Point 2 → E) (i j : Fin 3) : jet (twist i i F) j = 0 := by
  rw [twist_zero]
  fin_cases j <;> simp [jet, first, Function.comp_def]

theorem gram_left (hg : Gram U D P K) (i j k : Fin 3) (y : Point 2) (hy : radius y = 1) :
    ⟪jet (P i) k, P j y⟫ = rhs i j ⟪jet (K j) k, K i y⟫
      ⟪jet U k, D y⟫ ⟪jet U k, twist i j U y⟫ := by
  have he := jet_congr (F := fun x => ⟪P i x, P j y⟫)
    (J := fun x => rhs i j ⟪K j x, K i y⟫ ⟪U x, D y⟫ ⟪U x, twist i j U y⟫)
    (fun x hx => hg.relation i j x y hx hy) k
  rw [jet_inner_left (hg.translate i), jet_rhs i j k ((hg.special j).inner_left _)
    (hg.regular.inner_left _) (hg.regular.inner_left _), jet_inner_left (hg.special j),
    jet_inner_left hg.regular, jet_inner_left hg.regular] at he
  exact he

/-- The Gram relation holds with a jet component in either argument. -/
theorem gram_jet (hg : Gram U D P K) (i j k l : Fin 3) :
    ⟪jet (P i) k, jet (P j) l⟫ = rhs i j ⟪jet (K j) k, jet (K i) l⟫
      ⟪jet U k, jet D l⟫ ⟪jet U k, jet (twist i j U) l⟫ := by
  have he := jet_congr (F := fun y => ⟪jet (P i) k, P j y⟫)
    (J := fun y => rhs i j ⟪jet (K j) k, K i y⟫
      ⟪jet U k, D y⟫ ⟪jet U k, twist i j U y⟫)
    (gram_left hg i j k) l
  rw [jet_inner_right (hg.translate j), jet_rhs i j l ((hg.special i).inner_right _)
    (hg.scale.inner_right _) ((hg.regular.twist i j).inner_right _), jet_inner_right (hg.special i),
    jet_inner_right hg.scale, jet_inner_right (hg.regular.twist i j)] at he
  exact he

theorem pole_twist (hf : Regular F) {i : Fin 3} (hi : 0 ≠ i) :
    twist i 0 F (e 0) = first F (e 0) (e i) := by
  have he := congrFun (twist_axis hf hi) 0
  rw [Function.comp_apply, arc_zero] at he
  exact he

private theorem pole_term (hf : Regular U) (hs : Skew U) {i : Fin 3} (hi : 0 ≠ i) :
    ⟪U (e 0), first (twist 0 i U) (e 0) (e i)⟫ = ‖first U (e 0) (e i)‖ ^ 2 := by
  have ho := pair_e hi
  rw [← first_inner_right (hf.twist 0 i) ho]
  have he : (fun y => ⟪U (e 0), twist 0 i U y⟫) ∘ arc (e 0) (e i) =
      (fun y => ⟪twist i 0 U (e 0), U y⟫) ∘ arc (e 0) (e i) :=
    funext fun t => (hs i 0 _ _ (radius_e 0) (ho.rotated t).left).symm
  rw [first, he]
  refine (first_inner_right hf ho _).trans ?_
  rw [pole_twist hf hi, real_inner_self_eq_norm_sq]

/-- The angular part of the divergence of the jet. Each of the six
off-diagonal pairs contributes one tangent square. -/
theorem rotation_jet (hf : Regular U) (hi : Isotropic U) (hs : Skew U) :
    (∑ i, ∑ j, ⟪jet U i, jet (twist i j U) j⟫) = 6 * ‖first U (e 0) (e 1)‖ ^ 2 := by
  have h₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₂ : (0 : Fin 3) ≠ 2 := by decide
  have he := hi.first_sq hf (pair_e h₂) (pair_e h₁)
  simp only [Fin.sum_univ_three, jet_twist_self, inner_zero_right, zero_add, add_zero]
  simp only [jet_zero, jet_one, jet_two, pole_term hf hs h₁, pole_term hf hs h₂,
    pole_twist hf h₁, pole_twist hf h₂, tangent_twist hf h₁ h₂ (by decide), tangent_twist hf h₂ h₁ (by decide),
    real_inner_self_eq_norm_sq, he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
