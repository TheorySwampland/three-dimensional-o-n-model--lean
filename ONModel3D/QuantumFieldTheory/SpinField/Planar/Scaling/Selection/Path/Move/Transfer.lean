module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Reversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Product

/-! A change to the next letter base and composition with the recentered map realizes the full secant shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series Secant
open scoped Topology

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {w : ι → ℝ} {p q : Family ι X E} {u : Family ι X X}

/-- The recentered one-step map has zero constant term. -/
def renewal (u : Family ι X X) : Family ι X X :=
  (fun _ => FormalMultilinearSeries.id ℝ X 0) + (fun i => centered (u i))

theorem renewal_zero (u : Family ι X X) (i : ι) : renewal u i 0 = 0 := by
  ext v
  change (0 : X) + centered (u i) 0 v = 0
  rw [centered_zero,_root_.zero_apply,zero_add]

theorem renewal_bound (hu : BoundedCoeff l u) : BoundedCoeff l (renewal u) :=
  bounded_add (fun _ => isBigO_const_const _ one_ne_zero _) (centered_bounded hu)

theorem renewal_jet (u : Family ι X X) {m : ℕ} (hm : 1 ≤ m) (y : ι → X) (i : ι) :
    Path.origin (u i) + jet (renewal u) m y i = y i + jet u m y i := by
  rw [renewal,jet_add]
  change Path.origin (u i) + ((FormalMultilinearSeries.id ℝ X 0).partialSum (m+1) (y i) +
    (centered (u i)).partialSum (m+1) (y i)) = y i + (u i).partialSum (m+1) (y i)
  rw [id_jet _ hm,partialSum_split (u i)]
  abel

def transfer (q : Family ι X E) (u : Family ι X X) : Family ι X E :=
  fun i => (q i).comp (renewal u i)

theorem transfer_bound (hq : BoundedCoeff l q) (hu : BoundedCoeff l u) :
    BoundedCoeff l (transfer q u) := bounded_comp (renewal_bound hu) hq

variable [CompleteSpace E]

theorem Translates.transfer_close
    (h : Translates l w (fun i => Path.origin (u i)) p q)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (hu : BoundedCoeff l u)
    (h₀ : (fun n => Path.origin (u n)) =O[l] w) (hw : PositiveScale l w) :
    Close l w (transfer q u) (shift p u w) := by
  have hδ : Step l w p u (Series.apply (slope p u w) u) :=
    fun _ hy m N => Secant.evaluate hp hu h₀ hw.zero
      (hw.pos.mono fun _ h => h.le) tendsto_fst hy m N
  refine close_values (transfer_bound hq hu) (shift_bound hp (Order.one hu h₀) hw.zero) hw ?_
  intro y hy
  let t := (Prod.fst : ι × X → ι)
  have ht : Tendsto t (l ×ˢ ⊤) l := tendsto_fst
  let Y := fun _ : ℕ => y
  have hY : ∀ᶠ m in atTop, Y m =O[l ×ˢ ⊤] (w ∘ t) := Eventually.of_forall fun _ => hy
  have hZ := hw.zero.comp ht
  have hv := comp_values (renewal_bound hu) hq (renewal_zero u)
    (g := transfer q u) (Eventually.of_forall fun _ => rfl) hw.zero ht hY
  have hb : (fun i => Path.origin ((renewal u ∘ t) i)) =O[l ×ˢ ⊤] (w ∘ t) := by
    simp only [Function.comp_apply,Path.origin,renewal_zero,_root_.zero_apply]
    exact isBigO_zero _ _
  have hl := h.values_at hp hq hw.zero (h₀.trans_tendsto hw.zero) ht
    (values_bound (bounded_reindex (renewal_bound hu) ht) hZ hb hY)
  have hs := step_values hδ hp hu h₀ hw ht hZ (isBigO_refl _ _) hY
  have he : Agree (l ×ˢ ⊤) (w ∘ t)
      (values (p ∘ t) ((fun _ => (fun i => Path.origin (u i)) ∘ t) + values (renewal u ∘ t) Y))
      (values (p ∘ t) (Y + values (u ∘ t) Y)) := by
    intro N
    filter_upwards [eventually_ge_atTop 1] with m hm
    have eq : ((fun i => Path.origin (u i)) ∘ t) + values (renewal u ∘ t) Y m =
        Y m + values (u ∘ t) Y m := by
      funext i
      exact renewal_jet (u ∘ t) hm y i
    simp only [values,Pi.add_apply] at eq ⊢
    have hh := congrArg (fun x => jet (p ∘ t) m x) eq
    rw [hh]
    simp only [sub_self]
    exact isBigO_zero _ _
  have hsum := ((hv.symm.trans hl).trans he).trans hs.symm
  rw [← values_add] at hsum
  exact hsum

theorem Translates.transfer_modulo
    (h : Translates l w (fun i => Path.origin (u i)) p q)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (hu : BoundedCoeff l u)
    (h₀ : (fun n => Path.origin (u n)) =O[l] w) (hw : PositiveScale l w) :
    Modulo l w u (transfer q u) p :=
  ((h.transfer_close hp hq hu h₀ hw).modulo u).trans (shift_modulo hp (Order.one hu h₀) hw.zero)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
