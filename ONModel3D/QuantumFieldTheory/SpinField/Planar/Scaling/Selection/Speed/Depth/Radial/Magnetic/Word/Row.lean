module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Equation

/-! The three components of the period equation use the same truncation
degree. Pairing the rows preserves evaluation and the bounded drift ideal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology

variable {X V A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {l : Filter ℕ} {w : ℕ → ℝ} {u : Family ℕ X X}
    {p : Family ℕ X V} {a a' : Family ℕ X A} {b b' : Family ℕ X B}

def join (a : Family ℕ X A) (b : Family ℕ X B) : Family ℕ X (A × B) :=
  fun n => (a n).prod (b n)

theorem join_eq (a : Family ℕ X A) (b : Family ℕ X B) :
    join a b = Move.read (ContinuousLinearMap.inl ℝ A B) a +
      Move.read (ContinuousLinearMap.inr ℝ A B) b := by
  funext n k
  apply ContinuousMultilinearMap.ext
  intro x
  change (a n k x,b n k x) = (a n k x,(0:B)) + ((0:A),b n k x)
  simp

theorem join_bound (ha : BoundedCoeff l a) (hb : BoundedCoeff l b) :
    BoundedCoeff l (join a b) := by
  rw [join_eq]
  exact bounded_add (bounded_linear _ ha) (bounded_linear _ hb)

theorem join_modulo (hw : PositiveScale l w)
    (ha : Modulo l w u a a') (hb : Modulo l w u b b') :
    Modulo l w u (join a b) (join a' b') := by
  rw [join_eq,join_eq]
  exact (read_modulo _ hw ha).add (read_modulo _ hw hb)

variable {f f' : V → A} {g : V → B}

theorem eval_join (ha : Evaluates l w p f a) (hb : Evaluates l w p g b) :
    Evaluates l w p (fun x => (f x,g x)) (join a b) := by
  rw [join_eq]
  simpa using ha.combine hb (ContinuousLinearMap.inl ℝ A B) (ContinuousLinearMap.inr ℝ A B)

theorem eval_sub (ha : Evaluates l w p f a) (hb : Evaluates l w p f' a') :
    Evaluates l w p (fun x => f x - f' x) (a-a') := by
  refine ⟨bounded_sub ha.bounded hb.bounded,fun y hy => ?_⟩
  change Agree _ _ (values (a ∘ Prod.fst - a' ∘ Prod.fst) (fun _ => y)) _
  rw [values_sub]
  exact (ha.value y hy).sub (hb.value y hy)

theorem eval_map (L : A →L[ℝ] B) (ha : Evaluates l w p f a) :
    Evaluates l w p (fun x => L (f x)) (Move.read L a) := by
  refine ⟨bounded_linear L ha.bounded,fun y hy => ?_⟩
  exact (Agree.eq fun m => Eventually.of_forall fun z =>
    Secant.linear_jet L (a ∘ Prod.fst) m y z).trans ((ha.value y hy).linear L)

theorem eval_action {F : V → A →L[ℝ] B} {M : Family ℕ X (A →L[ℝ] B)}
    (hw : Tendsto w l (𝓝 0)) (hM : Evaluates l w p F M) (ha : Evaluates l w p f a) :
    Evaluates l w p (fun x => F x (f x)) (Series.apply M a) := by
  refine ⟨apply_bounded hM.bounded ha.bounded,fun y hy => ?_⟩
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have hz := hy.trans_tendsto (hw.comp ht)
  have h₁ := hM.value y hy
  have h₂ := ha.value y hy
  have hb := bounded_reindex ha.bounded ht
  have hc := bounded_reindex hM.bounded ht
  refine (values_action hc hb (hw.comp ht) (y := fun _ => y)
    (Eventually.of_forall fun _ => hy)).trans ?_
  refine h₁.action h₂ ?_ (Eventually.of_forall fun m => hb.jet_le hz m)
  filter_upwards [h₁.symm 0] with m hm
  simp only [pow_zero] at hm
  exact (hm.add (hc.jet_le hz m)).congr_left fun _ => sub_add_cancel _ _

theorem eval_congr {o : V} (hw : Tendsto w l (𝓝 0)) (hp : BoundedCoeff l p)
    (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (ha : Evaluates l w p f a) (he : f =ᶠ[𝓝 o] f') :
    Evaluates l w p f' a := by
  refine ⟨ha.bounded,fun y hy => (ha.value y hy).trans (Agree.eq fun m => ?_)⟩
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  exact (jet_limit (bounded_reindex hp ht) (ho.comp ht) (hy.trans_tendsto (hw.comp ht)) m).eventually he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
