module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Mask

/-! Read the full conditional at one additional site. The projected conditional pays exactly the prescribed fee. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference
open Trace (Local shown symbol conditional)
open Radial.Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch tape weave)
open scoped Classical

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
    {V I O W : Finset Site} {i : Site} {E : ℝ}

theorem projected (p : Law (Trace.Pattern F V)) (K : F → Law C)
    {G : Probe F C V} (h : Bounded (insert i I) O G) (hi : i ∈ V)
    (cost : Trace.cost univ (tape p K).mass (shown (I ∪ O)) (symbol i) (Trace.nearby W) ≤ E) :
    |sample p K G - sample p K (revised (tape p K) i I O W G)| ≤ E := by
  let q := tape p K
  let H (x : Trace.Pattern (F × C) V) (a : F) :=
    G (write i (Prod.fst ∘ x) a) (Prod.fst ∘ x) (Prod.snd ∘ x)
  let f := shown (I ∪ O) (A := F) (B := C) (S := V)
  have hF (x : Trace.Pattern F V) (y : Trace.Pattern C V) (a : F) :
      H (f (weave x y)) a = G (write i x a) x y := by
    have he : Prod.snd ∘ f (weave x y) = y := rfl
    unfold H
    rw [he]
    refine (h.inner _ y _ (write i x a) ?_).trans (h.outer _ y _ x ?_)
    · intro j hj
      by_cases hj' : j.val = i
      · simp [write,hj']
      have h₀ : j.val ∈ I := (mem_insert.mp hj).resolve_left hj'
      simp [write,hj',Function.comp_apply,f,shown,weave,h₀]
    · intro j hj
      simp [Function.comp_apply,f,shown,weave,hj]
  have hr := (redraw q f (symbol i) (Trace.nearby W) H (fun _ _ => h.unit ..)).trans cost
  rw [Carrier.Balance.tape_mean,Carrier.Balance.tape_mean] at hr
  have eq (x : Trace.Pattern F V) (y : Trace.Pattern C V) :
      write i x (symbol i (weave x y)) = x := by
    funext j
    unfold write
    split
    · next hj =>
      rw [symbol,Trace.fill_apply _ hi]
      exact congrArg x (Subtype.ext hj.symm)
    rfl
  simp only [hF,eq] at hr
  exact hr

theorem extended (p : Law (Trace.Pattern (F × C) V)) (R : Kernel (Trace.Pattern C V) (Trace.Pattern F V))
    (hR : Local W R.mass) {W' : Finset Site} (hs : W' ⊆ W) (he : Disjoint W' O) :
    Local W (extend R (draw p i (I ∪ O) W') (write i)).mass := by
  intro y y' hy
  have hv : branch (draw p i (I ∪ O) W') (write i) y =
      branch (draw p i (I ∪ O) W') (write i) y' := by
    have hx (x : Trace.Pattern F V) : (draw p i (I ∪ O) W').mass (y,x) =
        (draw p i (I ∪ O) W').mass (y',x) :=
      draw_same p he (fun _ _ => rfl) (fun j hj => hy j (hs hj))
    unfold branch
    congr 1
    funext x z
    simp only [push,hx]
  simp only [extend,bind,hv,hR y y' hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
