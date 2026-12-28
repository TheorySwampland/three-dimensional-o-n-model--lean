module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Through

/-! Change the base in magnetic coordinates for the full table and
the one-step drift simultaneously. The final remainder uses only
the measured displacement and the sum of the two actual speeds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u v : Family ι X X} {c d : Family ι X F} {w w' : ι → ℝ}
    {Y Z : Family ι F E} {g h : Family ι F F}

def Bound (l : Filter ι) (w : ι → ℝ) (x : ι → X) (p q : Family ι X E) : Prop :=
  ∀ i k : ℕ, i ≤ k → ∀ N : ℕ, (fun z : ι × X => q z.1 i (fun _ => z.2) -
    ((p z.1).changeOriginSeries i).partialSum (k+1-i) (x z.1) (fun _ => z.2))
      =O[l ×ˢ ⊤] fun z => (‖x z.1‖ ^ (k+1-i) + w z.1 ^ N) * ‖z.2‖ ^ i

theorem coordinate (P : E →L[ℝ] F)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hu : BoundedCoeff l u) (hv : BoundedCoeff l v)
    (hc : BoundedCoeff l c) (hd : BoundedCoeff l d)
    (h₀ : Secant.Step l w (column P p) u c) (h₁ : Secant.Step l w' (column P q) v d)
    (ho : (fun i => origin (u i)) =O[l] w) (ho' : (fun i => origin (v i)) =O[l] w')
    (hw : PositiveScale l w) (hw' : PositiveScale l w') (hx : Tendsto x l (𝓝 0))
    (hw₀ : w =O[l] a) (hw₁ : w' =O[l] a) (hx' : x =O[l] a)
    (ha : a =O[l] scale x (w+w') 1) (ha' : PositiveScale l a)
    (hP : LowerBound l (column P p)) {ψ : Family ι F X}
    (hr : Reversion l (column P q) ψ)
    (ht : Translates l a x p q) (hf : Translates l a x u v)
    (hY : BoundedCoeff l Y) (hZ : BoundedCoeff l Z)
    (hg : BoundedCoeff l g) (hh : BoundedCoeff l h)
    (hY' : ∀ᶠ i in l, (Y i).comp (column P p i) = p i)
    (hZ' : ∀ᶠ i in l, (Z i).comp (column P q i) = q i)
    (hg' : ∀ᶠ i in l, (g i).comp (column P p i) = c i)
    (hh' : ∀ᶠ i in l, (h i).comp (column P q i) = d i) :
    Bound l (w+w') (offset P p q) Y Z ∧ Bound l (w+w') (offset P p q) g h := by
  have hy := ht.through P hp hq hr ha' hx' ht hp hq hY hZ hY' hZ'
  have hd' := ht.displacement P hp hq hu hv hf hc hd h₀ h₁ ho ho' hw hw' ha' hw₀ hw₁ hx'
  have hz := ht.through P hp hq hr ha' hx' hd' hc hd hg hh hg' hh'
  have hs : Small l x (w+w') := by
    refine ⟨hx, ?_, (hw.pos.and hw'.pos).mono fun _ hi => (add_pos hi.1 hi.2).le⟩
    simpa only [zero_add] using! hw.zero.add hw'.zero
  have hδ := ht.reverse_bound P hp hs ha hP
  have hδ' : Small l (offset P p q) (w+w') :=
    ⟨(ht.offset_bound P hp ha'.zero hx').trans_tendsto ha'.zero, hs.speed, hs.nonneg⟩
  exact ⟨fun _ _ hi N => hy.estimate hY hδ' hδ hi N,
    fun _ _ hi N => hz.estimate hg hδ' hδ hi N⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
