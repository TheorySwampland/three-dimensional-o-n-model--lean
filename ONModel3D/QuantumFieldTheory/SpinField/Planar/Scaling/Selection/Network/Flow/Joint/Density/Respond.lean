module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Probe

/-! The sampled response solves the same contact system with the actual probe and source columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (N : Tuning κ)

def colors {P : Type} [MeasurableSpace P]
    (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (X : F.Quantity o (P × (Fin 2 × Fin r))) (c : Fin 2) (i : P) : J :=
  pick D M π T u x X (fun j => (i,c,j))

include hx h₀ in
theorem respond (K : F.Quantity o ((κ ⊕ Fin 2) × (κ ⊕ Fin 2))) (hK : K.weight = Weight.one)
    (X : F.Quantity o (κ × (Fin 2 × Fin r))) (hX : X.weight = Weight.one)
    (c : Fin 2) :
    colors D M π T u x (F.respond K hK X hX) c =
      Block.solve (Block.full D M π u x K) (colors D M π T u x X c) := by
  funext i
  erw [colors,Frame.respond,pick_act D M π T hx h₀,Block.solve_apply]
  rfl

include hx h₀ in
theorem fixed (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    (hp : F.Paid N F.bound) (i : κ) (c : Fin 2) :
    Block.right (F.fixed N G hG) D M π u x i c =
      ∑ k, F.ends.left i k • π (read o u x D M (F.husks N G hG) (F.sample N k c)) := by
  let f k := scalar o u x (F.husks N G hG) (F.sample N k c)
  have he : scalar o u x (F.fixed N G hG) (i,c) = fun z => ∑ k, F.ends.left i k * f k z :=
    funext fun _ => hp.fixed_form G hG i c
  have hs : sample D M (fun z => ∑ k, F.ends.left i k * f k z) =
      ∑ k, algebraMap ℝ (Separated.Quotient D M) (F.ends.left i k) * sample D M (f k) :=
    (Mark.Trace.jet D M).weighted (F.ends.left i)
      (fun k => analytic o u hx h₀ (F.husks N G hG) (F.sample N k c))
  rw [Block.right,Matrix.of_apply,read,he,hs]
  simp only [map_sum,map_mul,AlgHom.commutes,Algebra.smul_def,f,read]

include hx h₀ in
theorem source (E : F.Quantity o (Frame.Place r)) (he : E.weight = F.placed r)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    (hp : F.Paid N F.bound) (i : κ) (c : Fin 2) :
    colors D M π T u x (F.source N E he G hG) c i =
      ∑ k, F.ends.left i k • result D M π T u x (F.halo N E he G hG) (F.sample N k c) := by
  erw [colors,Frame.source,Frame.probe,pick_sum D M π T hx h₀]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pick,result,row,row,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv := analytic o u hx h₀ (F.halo N E he G hG) (F.sample N k c,j)
  erw [constant D M π _ _ hv (F.ends.left i k) (fun z => ?_),smul_mul_assoc]
  · rfl
  exact congrArg (· * scalar o u x (F.halo N E he G hG) (F.sample N k c,j) z)
    (Weight.trim_one F.ratio.property F.cost_pos
      (σ := fun q : κ × (Fin 2 × Fin r) => Frame.rooted (F.sample N k q.2.1))
      .of_discrete (u := fun q : κ × (Fin 2 × Fin r) => F.ends.left q.1 k)
      (K := F.bound) (p := (i,c,j)) (hp.probe k i c))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
